/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Turbo)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Logarithmic partners are not states: Jordan-block exclusion

The logarithmic-partner paragraph of *s = Δ* v13 (§ "Which holes are
states", analytic there, no Lean identifier claimed): at a zero `ρ` of order
`m > 1` the further holes are the logarithmic partners
`x^{ρ-1} (log x)^j`, `0 < j < m`. Dilations act on them by a Jordan block,
and their Cesàro norm is infinite by direct computation of the mean of
`(log x)^{2j}` over `[1/R, R]`. A unitary dilation is diagonalizable on every
finite-dimensional invariant subspace, so it cannot carry a Jordan block:
only the mode `j = 0` is a state.

Formalized here, in three exact pieces:

1. **Cesàro mean of the partner** (`logPartnerCesaroMean_eq`,
   `tendsto_logPartnerCesaroMean_atTop`): for `Re ρ = 1/2`,
   `|x^{ρ-1} (log x)^j|² = (log x)^{2j} / x`, and
   `(2 log R)⁻¹ ∫_{1/R}^{R} (log x)^{2j} dx/x = (log R)^{2j} / (2j+1)`
   exactly, for every `R > 1` and every `j`. For `j ≥ 1` this tends to `∞`
   as `R → ∞`: infinite Cesàro norm. (At `j = 0` it is `1`, the normalized
   state, matching `cesaroIntegral_half_div` in `CesaroClosedForm`.)
2. **Jordan action of dilation/translation** (`partnerMode_shift_one`): in
   the log variable `u = log x`, the partner mode is
   `partnerMode γ j u = e^{iγu} u^j`, and translation by `t` acts on the
   `j = 1` partner by the Jordan block
   `partnerMode γ 1 (u + t) = e^{iγt} (partnerMode γ 1 u + t · partnerMode γ 0 u)`.
3. **No Jordan block for a unitary** (`eq_zero_of_isometry_jordan`): if `U`
   is a linear isometry of a complex inner product space (in particular a
   unitary dilation restricted to a finite-dimensional invariant subspace,
   or the whole unitary group element), `U w = μ • w` and
   `U v = μ • v + w`, then `w = 0`: there is no generalized eigenvector of
   rank `2`. Finite-dimensionality is not needed; inner-product preservation
   alone excludes the block. Hence a logarithmic partner, which dilation
   moves by a nonzero multiple of the `j = 0` mode (piece 2 with `t ≠ 0`),
   cannot lie in any invariant subspace on which dilation is unitary.
-/

open Filter intervalIntegral
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace GppLogPartner

/-! ## 1. The Cesàro mean of `(log x)^{2j}` -/

/-- The Cesàro mean of the squared logarithmic partner on the line:
`(2 log R)⁻¹ ∫_{1/R}^{R} (log x)^{2j} dx / x`, i.e. `ω(|x^{ρ-1}(log x)^j|²)`
for `Re ρ = 1/2`, with `ω` the paper's mean
`(2 log R)⁻¹ ∫_{1/R}^{R} |f|² dx`. -/
def logPartnerCesaroMean (j : ℕ) (R : ℝ) : ℝ :=
  (2 * Real.log R)⁻¹ * ∫ x in (1 / R)..R, (Real.log x) ^ (2 * j) / x

/-- Antiderivative: `d/dx [(log x)^{2j+1} / (2j+1)] = (log x)^{2j} / x`
for `x ≠ 0`. -/
theorem hasDerivAt_log_pow_div (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (Real.log y) ^ (2 * j + 1) / (2 * j + 1 : ℕ))
      ((Real.log x) ^ (2 * j) / x) x := by
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have h2 := (h1.pow (2 * j + 1)).div_const ((2 * j + 1 : ℕ) : ℝ)
  refine h2.congr_deriv ?_
  rw [show 2 * j + 1 - 1 = 2 * j from by omega]
  field_simp

/-- **Exact Cesàro mean.** For `R > 1`,
`(2 log R)⁻¹ ∫_{1/R}^{R} (log x)^{2j} dx/x = (log R)^{2j} / (2j+1)`. -/
theorem logPartnerCesaroMean_eq (j : ℕ) {R : ℝ} (hR : 1 < R) :
    logPartnerCesaroMean j R = (Real.log R) ^ (2 * j) / (2 * j + 1 : ℕ) := by
  have hR0 : (0 : ℝ) < R := lt_trans one_pos hR
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hle : (1 : ℝ) / R ≤ R := by
    rw [div_le_iff₀ hR0]
    nlinarith [hR]
  have hpos : ∀ x ∈ Set.uIcc (1 / R) R, (0 : ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / R) hx.1
  have hint : IntervalIntegrable (fun x : ℝ => (Real.log x) ^ (2 * j) / x)
      MeasureTheory.volume (1 / R) R := by
    apply ContinuousOn.intervalIntegrable
    refine ((Real.continuousOn_log.mono ?_).pow _).div continuousOn_id ?_
    · intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (hpos x hx)
    · intro x hx
      exact ne_of_gt (hpos x hx)
  have hderiv : ∀ x ∈ Set.uIcc (1 / R) R,
      HasDerivAt (fun y : ℝ => (Real.log y) ^ (2 * j + 1) / (2 * j + 1 : ℕ))
        ((Real.log x) ^ (2 * j) / x) x :=
    fun x hx => hasDerivAt_log_pow_div j (ne_of_gt (hpos x hx))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlog_inv : Real.log (1 / R) = -Real.log R := by
    rw [Real.log_div one_ne_zero hR0.ne', Real.log_one, zero_sub]
  unfold logPartnerCesaroMean
  rw [hFTC, hlog_inv]
  have hodd : (-Real.log R) ^ (2 * j + 1) = -(Real.log R) ^ (2 * j + 1) := by
    rw [neg_pow, Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
  rw [hodd]
  field_simp
  ring

/-- At `j = 0` the mean is `1`: the normalized state on the line. -/
theorem logPartnerCesaroMean_zero {R : ℝ} (hR : 1 < R) :
    logPartnerCesaroMean 0 R = 1 := by
  rw [logPartnerCesaroMean_eq 0 hR]
  simp

/-- **Infinite Cesàro norm for `j ≥ 1`.** The mean `(log R)^{2j} / (2j+1)`
tends to `∞` as `R → ∞`: the logarithmic partner is not a state of the
unitary (Cesàro) theory. -/
theorem tendsto_logPartnerCesaroMean_atTop {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (logPartnerCesaroMean j) atTop atTop := by
  have hev : logPartnerCesaroMean j =ᶠ[atTop]
      fun R : ℝ => (Real.log R) ^ (2 * j) / (2 * j + 1 : ℕ) :=
    (eventually_gt_atTop 1).mono fun R hR => logPartnerCesaroMean_eq j hR
  refine Tendsto.congr' hev.symm ?_
  have hpow : Tendsto (fun R : ℝ => (Real.log R) ^ (2 * j)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * j ≠ 0)).comp Real.tendsto_log_atTop
  exact hpow.atTop_div_const (by positivity : (0 : ℝ) < (2 * j + 1 : ℕ))

/-! ## 2. The Jordan action of translation on the partner mode -/

/-- The logarithmic partner mode in the log variable `u = log x`:
`e^{iγu} u^j`, i.e. `x^{ρ-1} (log x)^j` with `ρ = 1/2 + iγ` up to the
half-density factor `x^{-1/2}`. -/
def partnerMode (γ : ℝ) (j : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (γ * u * Complex.I) * (u : ℂ) ^ j

/-- **Jordan block.** Translation by `t` (dilation in `x`) acts on the
`j = 1` partner by `e^{iγt}` times itself plus `t` times the `j = 0` mode:
a genuine Jordan block whenever `t ≠ 0`. -/
theorem partnerMode_shift_one (γ t u : ℝ) :
    partnerMode γ 1 (u + t) =
      Complex.exp (γ * t * Complex.I) *
        (partnerMode γ 1 u + (t : ℂ) * partnerMode γ 0 u) := by
  unfold partnerMode
  simp only [pow_one, pow_zero, mul_one]
  have hexp : Complex.exp (γ * (u + t) * Complex.I) =
      Complex.exp (γ * t * Complex.I) * Complex.exp (γ * u * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show ((u + t : ℝ) : ℂ) = (u : ℂ) + (t : ℂ) by push_cast; ring, hexp]
  ring

/-! ## 3. A unitary carries no Jordan block -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Jordan-block exclusion.** Let `U` be a linear isometry of a complex
inner product space — in particular a unitary dilation, on the whole space
or on any finite-dimensional invariant subspace. If `w` is an eigenvector,
`U w = μ • w`, and `v` is a generalized eigenvector of rank `2`,
`U v = μ • v + w`, then `w = 0`. There is no nontrivial Jordan block; the
logarithmic partner of piece 2, moved by dilation through a nonzero
multiple of the eigenmode, cannot be a vector of a unitary dilation theory. -/
theorem eq_zero_of_isometry_jordan (U : E →ₗᵢ[ℂ] E) (μ : ℂ) (v w : E)
    (hw : U w = μ • w) (hv : U v = μ • v + w) : w = 0 := by
  by_contra hw0
  -- `|μ| = 1`, since `U` preserves the norm of the nonzero eigenvector `w`.
  have hnorm : ‖μ‖ = 1 := by
    have h1 : ‖U w‖ = ‖w‖ := U.norm_map w
    rw [hw, norm_smul] at h1
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    exact (mul_eq_right₀ hwpos.ne').mp h1
  -- Inner-product preservation applied to the pair `(w, v)`.
  have hinner : inner ℂ (U w) (U v) = inner ℂ w v := U.inner_map_map w v
  rw [hw, hv, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left] at hinner
  -- `conj μ * (μ * ⟪w, v⟫ + ⟪w, w⟫) = ⟪w, v⟫` and `conj μ * μ = 1`.
  have hμμ : (starRingEnd ℂ) μ * μ = 1 := by
    rw [RCLike.conj_mul]
    simp [hnorm]
  have hww : (0 : ℝ) < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) 2
  have hself : inner ℂ w w = (‖w‖ ^ 2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have key : (starRingEnd ℂ) μ * ((‖w‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have h := hinner
    rw [hself, ← mul_assoc, hμμ, one_mul] at h
    exact add_eq_left.mp h
  have hμ0 : μ ≠ 0 := by
    intro hμ
    rw [hμ] at hnorm
    simp at hnorm
  have : ((‖w‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exfalso
      apply hμ0
      have h2 := congrArg (starRingEnd ℂ) h
      simpa using h2
    · exact h
  have : ‖w‖ ^ 2 = 0 := by exact_mod_cast this
  linarith

/-- The same exclusion for a unitary equivalence `U : E ≃ₗᵢ[ℂ] E`
(the form of `GppZeroHilbert.evolve`), on any invariant subspace. -/
theorem eq_zero_of_unitary_jordan (U : E ≃ₗᵢ[ℂ] E) (μ : ℂ) (v w : E)
    (hw : U w = μ • w) (hv : U v = μ • v + w) : w = 0 :=
  eq_zero_of_isometry_jordan U.toLinearIsometry μ v w hw hv

end GppLogPartner

#print axioms GppLogPartner.logPartnerCesaroMean_eq
#print axioms GppLogPartner.tendsto_logPartnerCesaroMean_atTop
#print axioms GppLogPartner.partnerMode_shift_one
#print axioms GppLogPartner.eq_zero_of_isometry_jordan
#print axioms GppLogPartner.eq_zero_of_unitary_jordan
