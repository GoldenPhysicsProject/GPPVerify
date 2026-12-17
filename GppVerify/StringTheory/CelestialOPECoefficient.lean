/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.StringTheory.CelestialGaussianFalsifier
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# C3: the celestial OPE coefficient `B(Δ₁ - 1, Δ₂ - 1)`

Lane C3 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-17, 06:53 EST).

In v5 the celestial section carries no smooth three-point coefficient: the MHV three-point
amplitude is distributional. The beta function enters through the OPE coefficient
`B(Δ₁ - 1, Δ₂ - 1) = Γ(Δ₁ - 1) Γ(Δ₂ - 1) / Γ(Δ₁ + Δ₂ - 2)`, with the simplex form
`∫₀¹ t^(Δ₁ - 2) (1 - t)^(Δ₂ - 2) dt` for `Re Δᵢ > 1`. This file proves statements about that
coefficient.

## Statements

* `opeCoeff Δ₁ Δ₂ := Γ(Δ₁ - 1) Γ(Δ₂ - 1) / Γ(Δ₁ + Δ₂ - 2)` over `Complex.Gamma`.
  `opeCoeff_comm`: symmetric in the two variables. `opeCoeff_shift₁`, `opeCoeff_shift₂`: the shift
  recurrences `opeCoeff (Δ₁ + 1) Δ₂ = (Δ₁ - 1) / (Δ₁ + Δ₂ - 2) · opeCoeff Δ₁ Δ₂` under the named
  hypotheses `Δ₁ - 1 ≠ 0` and `Δ₁ + Δ₂ - 2 ≠ 0` (and symmetrically).
* `opeCoeff_softResidue₁`, `opeCoeff_softResidue₂`: the soft residue at `Δ₁ → 1` is `1`,
  `(Δ₁ - 1) · opeCoeff Δ₁ Δ₂ → 1` in the punctured neighbourhood, under the named hypothesis
  `∀ m : ℕ, Δ₂ - 1 ≠ -m` (that is, `Δ₂ - 1` is not a nonpositive integer); symmetrically in `Δ₂`.
  The residues at `Δ₁ = 1 - k` for `k ≥ 1` are the next layer.
* `gauss₂ Δ₁ Δ₂ := exp((Δ₁ - 1)² + (Δ₂ - 1)²)`, the two-variable Gaussian factor of F1.
  `opeCoeff_mul_gauss₂_softResidue₁`: the soft residue of `opeCoeff · gauss₂` at `Δ₁ → 1` is
  `exp((Δ₂ - 1)²)`. `gauss₂_residue_two`: at `Δ₂ = 2` it is `exp 1 ≠ 1`, and
  `soft_residue_matching_excludes_gauss₂` states that the multiplied coefficient does not carry the
  residue `1`. Soft-residue matching at normalisation `1` excludes the Gaussian factor of
  `GppVerify.StringTheory.CelestialGaussianFalsifier`.
* `opeCoeff_eq_betaIntegral`, `opeCoeff_eq_simplex`: for `Re Δ₁ > 1` and `Re Δ₂ > 1`, `opeCoeff` is
  Mathlib's `Complex.betaIntegral (Δ₁ - 1) (Δ₂ - 1)`, the simplex integral
  `∫₀¹ t^(Δ₁ - 2) (1 - t)^(Δ₂ - 2) dt`.

## Scope

v5 states the celestial bootstrap uniqueness conjecture in prose: conformal covariance, the
principal-series spectrum, soft limits with fixed normalisations, OPE residue matching in every
channel, and crossing. This file defines no predicate for it; the statements above are the proved
layer under it.
-/

open Complex Filter Topology

namespace GppCelestialOPE

/-- The celestial OPE coefficient `B(Δ₁ - 1, Δ₂ - 1) = Γ(Δ₁ - 1) Γ(Δ₂ - 1) / Γ(Δ₁ + Δ₂ - 2)`. -/
noncomputable def opeCoeff (a b : ℂ) : ℂ := Gamma (a - 1) * Gamma (b - 1) / Gamma (a + b - 2)

/-! ## Algebra -/

theorem opeCoeff_comm (a b : ℂ) : opeCoeff a b = opeCoeff b a := by
  unfold opeCoeff
  rw [add_comm a b, mul_comm (Gamma (a - 1))]

/-- Shift recurrence in the first variable. -/
theorem opeCoeff_shift₁ (a b : ℂ) (ha : a - 1 ≠ 0) (hab : a + b - 2 ≠ 0) :
    opeCoeff (a + 1) b = (a - 1) / (a + b - 2) * opeCoeff a b := by
  unfold opeCoeff
  have h1 : Gamma (a + 1 - 1) = (a - 1) * Gamma (a - 1) := by
    rw [← Gamma_add_one _ ha]; congr 1; ring
  have h2 : Gamma (a + 1 + b - 2) = (a + b - 2) * Gamma (a + b - 2) := by
    rw [← Gamma_add_one _ hab]; congr 1; ring
  rw [h1, h2]
  simp only [div_eq_mul_inv, mul_inv]
  have : (a + b - 2) * (a + b - 2)⁻¹ = 1 := mul_inv_cancel₀ hab
  field_simp

/-- Shift recurrence in the second variable. -/
theorem opeCoeff_shift₂ (a b : ℂ) (hb : b - 1 ≠ 0) (hab : a + b - 2 ≠ 0) :
    opeCoeff a (b + 1) = (b - 1) / (a + b - 2) * opeCoeff a b := by
  rw [opeCoeff_comm a (b + 1), opeCoeff_comm a b, opeCoeff_shift₁ b a hb (by rwa [add_comm])]
  rw [add_comm b a]

/-! ## Soft residue at `Δ₁ → 1` -/

/-- The soft residue at `Δ₁ → 1` is `1`, under the named hypothesis that `Δ₂ - 1` is not a
nonpositive integer. -/
theorem opeCoeff_softResidue₁ (b : ℂ) (hb : ∀ m : ℕ, b - 1 ≠ -m) :
    Tendsto (fun a => (a - 1) * opeCoeff a b) (𝓝[≠] 1) (𝓝 1) := by
  have hΓb : Gamma (b - 1) ≠ 0 := Gamma_ne_zero hb
  have hcont₁ : ContinuousAt Gamma 1 := (differentiableAt_Gamma_one).continuousAt
  have hcont₂ : ContinuousAt (fun a : ℂ => Gamma (a + b - 2)) 1 := by
    have hd : DifferentiableAt ℂ Gamma (1 + b - 2) :=
      differentiableAt_Gamma _ (fun m => by
        have := hb m
        intro h; apply this; linear_combination h)
    have : ContinuousAt Gamma (1 + b - 2) := hd.continuousAt
    exact this.comp (f := fun a : ℂ => a + b - 2) (by fun_prop)
  have hlim : Tendsto (fun a : ℂ => Gamma a * Gamma (b - 1) / Gamma (a + b - 2)) (𝓝 1)
      (𝓝 (Gamma 1 * Gamma (b - 1) / Gamma (1 + b - 2))) := by
    refine (hcont₁.tendsto.mul tendsto_const_nhds).div hcont₂.tendsto ?_
    have hd : Gamma (1 + b - 2) = Gamma (b - 1) := by congr 1; ring
    rw [hd]; exact hΓb
  have hval : Gamma 1 * Gamma (b - 1) / Gamma (1 + b - 2) = 1 := by
    have hd : Gamma (1 + b - 2) = Gamma (b - 1) := by congr 1; ring
    rw [hd, Gamma_one, one_mul, div_self hΓb]
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  unfold opeCoeff
  have hΓ : Gamma a = (a - 1) * Gamma (a - 1) := by
    rw [← Gamma_add_one _ ha']; congr 1; ring
  rw [hΓ]
  ring

/-- The soft residue at `Δ₂ → 1` is `1`, under the named hypothesis that `Δ₁ - 1` is not a
nonpositive integer. -/
theorem opeCoeff_softResidue₂ (a : ℂ) (ha : ∀ m : ℕ, a - 1 ≠ -m) :
    Tendsto (fun b => (b - 1) * opeCoeff a b) (𝓝[≠] 1) (𝓝 1) := by
  simpa only [opeCoeff_comm a] using opeCoeff_softResidue₁ a ha

/-! ## Soft-residue matching excludes the Gaussian factor of F1 -/

/-- The two-variable Gaussian factor of F1. -/
noncomputable def gauss₂ (a b : ℂ) : ℂ := cexp ((a - 1) ^ 2 + (b - 1) ^ 2)

theorem gauss₂_continuous₁ (b : ℂ) : Continuous fun a => gauss₂ a b := by
  unfold gauss₂; fun_prop

/-- The soft residue of `opeCoeff · gauss₂` at `Δ₁ → 1` is `exp((Δ₂ - 1)²)`. -/
theorem opeCoeff_mul_gauss₂_softResidue₁ (b : ℂ) (hb : ∀ m : ℕ, b - 1 ≠ -m) :
    Tendsto (fun a => (a - 1) * (opeCoeff a b * gauss₂ a b)) (𝓝[≠] 1)
      (𝓝 (cexp ((b - 1) ^ 2))) := by
  have h := (opeCoeff_softResidue₁ b hb).mul
    (((gauss₂_continuous₁ b).tendsto 1).mono_left nhdsWithin_le_nhds)
  have hv : (1 : ℂ) * gauss₂ 1 b = cexp ((b - 1) ^ 2) := by
    unfold gauss₂; simp
  rw [hv] at h
  refine h.congr fun a => ?_
  ring

theorem gauss₂_residue_two : cexp (((2 : ℂ) - 1) ^ 2) = cexp 1 := by norm_num

theorem exp_one_ne_one : cexp (1 : ℂ) ≠ 1 := by
  intro h
  have h2 : ‖cexp (1 : ℂ)‖ = ‖(1 : ℂ)‖ := by rw [h]
  rw [Complex.norm_exp, norm_one] at h2
  simp at h2

/-- At `Δ₂ = 2` the multiplied coefficient does not carry the soft residue `1` at `Δ₁ → 1`:
soft-residue matching at normalisation `1` excludes the Gaussian factor. -/
theorem soft_residue_matching_excludes_gauss₂ :
    ¬ Tendsto (fun a => (a - 1) * (opeCoeff a 2 * gauss₂ a 2)) (𝓝[≠] 1) (𝓝 1) := by
  intro h
  have hb : ∀ m : ℕ, (2 : ℂ) - 1 ≠ -m := by
    intro m h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 := opeCoeff_mul_gauss₂_softResidue₁ 2 hb
  have := tendsto_nhds_unique h h2
  rw [gauss₂_residue_two] at this
  exact exp_one_ne_one this.symm

/-! ## The simplex integral -/

/-- For `Re Δ₁ > 1` and `Re Δ₂ > 1`, `opeCoeff` is Mathlib's beta integral. -/
theorem opeCoeff_eq_betaIntegral (a b : ℂ) (ha : 1 < a.re) (hb : 1 < b.re) :
    opeCoeff a b = betaIntegral (a - 1) (b - 1) := by
  have h1 : 0 < (a - 1).re := by simpa using ha
  have h2 : 0 < (b - 1).re := by simpa using hb
  have h3 : 0 < ((a - 1) + (b - 1)).re := by simp at *; linarith
  have key := Gamma_mul_Gamma_eq_betaIntegral h1 h2
  have hne : Gamma ((a - 1) + (b - 1)) ≠ 0 := Gamma_ne_zero_of_re_pos h3
  unfold opeCoeff
  have e : a + b - 2 = (a - 1) + (b - 1) := by ring
  rw [e, key, mul_div_cancel_left₀ _ hne]

/-- The simplex form `∫₀¹ t^(Δ₁ - 2) (1 - t)^(Δ₂ - 2) dt`. -/
theorem opeCoeff_eq_simplex (a b : ℂ) (ha : 1 < a.re) (hb : 1 < b.re) :
    opeCoeff a b = ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a - 2) * (1 - (t : ℂ)) ^ (b - 2) := by
  rw [opeCoeff_eq_betaIntegral a b ha hb]
  unfold betaIntegral
  have e1 : a - 1 - 1 = a - 2 := by ring
  have e2 : b - 1 - 1 = b - 2 := by ring
  rw [e1, e2]

#print axioms opeCoeff_comm
#print axioms opeCoeff_shift₁
#print axioms opeCoeff_shift₂
#print axioms opeCoeff_softResidue₁
#print axioms opeCoeff_softResidue₂
#print axioms opeCoeff_mul_gauss₂_softResidue₁
#print axioms soft_residue_matching_excludes_gauss₂
#print axioms opeCoeff_eq_betaIntegral
#print axioms opeCoeff_eq_simplex

end GppCelestialOPE
