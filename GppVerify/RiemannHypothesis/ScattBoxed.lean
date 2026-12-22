/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PosFourier
import GppVerify.RiemannHypothesis.ArchScattering
import GppVerify.RiemannHypothesis.ShiftContour
import GppVerify.RiemannHypothesis.ScattSummary

/-!
# The boxed scattering identity on `L²(ℝ)`

Stage 1: growth and continuity of the archimedean phase density `ρ`, and the integrability of
`r · t` for `t` Schwartz and `r` continuous of linear growth.
-/

noncomputable section

namespace GppScattBoxed

open scoped ContDiff
open MeasureTheory FourierTransform GppAlphaHalfShift GppFourierMult GppFourierPrime
  GppCommStabPosition GppPosFourier GppArchVacuum GppArchScattering

theorem rho_continuous : Continuous rho := by
  unfold rho
  refine Continuous.sub ?_ continuous_const
  refine Complex.continuous_re.comp ?_
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  have hre : 0 < (aex (-ξ)).re := by rw [aex_re]; norm_num
  have hc : Continuous fun x : ℝ => aex (-x) := by
    unfold aex
    fun_prop
  exact (GppXiLineBounds.continuousAt_digamma hre).comp (f := fun x : ℝ => aex (-x)) hc.continuousAt

/-- **Linear growth of `ρ`.** -/
theorem abs_rho_le : ∃ C : ℝ, ∀ ξ : ℝ, |rho ξ| ≤ C * (1 + |ξ|) := by
  obtain ⟨C, hC⟩ := GppShiftContour.norm_digamma_strip_le
  refine ⟨|C| * (1 + 2 * Real.pi) + |Real.log Real.pi|, fun ξ => ?_⟩
  have hd := hC (1 / 2) (2 * Real.pi * ξ) ⟨le_refl _, by norm_num⟩
  have e : ((((1 / 2 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) / 2) = aex (-ξ) := by
    unfold aex
    push_cast
    ring
  rw [e] at hd
  have h1 : |rho ξ| ≤ ‖Complex.digamma (aex (-ξ))‖ + |Real.log Real.pi| := by
    unfold rho
    calc |(Complex.digamma (aex (-ξ))).re - Real.log Real.pi|
        ≤ |(Complex.digamma (aex (-ξ))).re| + |Real.log Real.pi| := abs_sub _ _
      _ ≤ ‖Complex.digamma (aex (-ξ))‖ + |Real.log Real.pi| := by
        gcongr
        exact Complex.abs_re_le_norm _
  have h2 : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rw [h2] at hd
  have hC0 : C ≤ |C| := le_abs_self C
  have hξ : 0 ≤ |ξ| := abs_nonneg ξ
  have hπ : 0 < Real.pi := Real.pi_pos
  have hl : 0 ≤ |Real.log Real.pi| := abs_nonneg _
  have hc0 : 0 ≤ |C| := abs_nonneg C
  nlinarith [mul_nonneg hc0 hξ, mul_nonneg (mul_nonneg hc0 hξ) hπ.le, mul_nonneg hl hξ,
    mul_nonneg (sub_nonneg.mpr hC0) (by positivity : 0 ≤ 1 + 2 * Real.pi * |ξ|)]

/-- A continuous function of linear growth times a Schwartz function is in `L¹ ∩ L²`. -/
theorem lin_mul_schwartz {r : ℝ → ℂ} (hr : Continuous r) {K : ℝ}
    (hK : ∀ ξ, ‖r ξ‖ ≤ K * (1 + |ξ|)) (t : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ => r ξ * t ξ) ∧ MemLp (fun ξ => r ξ * t ξ) 2 := by
  have hm : AEStronglyMeasurable (fun ξ => r ξ * t ξ) volume :=
    (hr.mul t.continuous).aestronglyMeasurable
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg (r 0)).trans (hK 0)
    simpa using this
  have i0 := t.integrable_pow_mul (volume : Measure ℝ) 0
  have i1 := t.integrable_pow_mul (volume : Measure ℝ) 1
  have i2 := t.integrable_pow_mul (volume : Measure ℝ) 2
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖t ξ‖ ≤ B :=
    ⟨‖t.toBoundedContinuousFunction‖, norm_nonneg _, fun ξ =>
      BoundedContinuousFunction.norm_coe_le_norm t.toBoundedContinuousFunction ξ⟩
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' ((i0.add i1).const_mul K) hm (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have : ‖r ξ‖ * ‖t ξ‖ ≤ K * (1 + |ξ|) * ‖t ξ‖ :=
      mul_le_mul_of_nonneg_right (hK ξ) (norm_nonneg _)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [this]
  · rw [memLp_two_iff_integrable_sq_norm hm]
    refine Integrable.mono' (((i0.add i2).const_mul (2 * K ^ 2 * B))) ?_
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (hm.norm.pow 2)
    · rw [norm_pow, norm_norm, norm_mul]
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have h1 : ‖r ξ‖ * ‖t ξ‖ ≤ K * (1 + |ξ|) * ‖t ξ‖ :=
        mul_le_mul_of_nonneg_right (hK ξ) (norm_nonneg _)
      have h2 : (‖r ξ‖ * ‖t ξ‖) ^ 2 ≤ (K * (1 + |ξ|) * ‖t ξ‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (K * (1 + |ξ|) * ‖t ξ‖) ^ 2 = K ^ 2 * ((1 + |ξ|) ^ 2 * ‖t ξ‖ ^ 2) := by ring
      have h4 : ‖t ξ‖ ^ 2 ≤ B * ‖t ξ‖ := by
        nlinarith [hB ξ, norm_nonneg (t ξ)]
      have h5 : (1 + |ξ|) ^ 2 ≤ 2 * (1 + |ξ| ^ 2) := by nlinarith [abs_nonneg ξ, sq_nonneg (1 - |ξ|)]
      have h6 : (1 + |ξ|) ^ 2 * ‖t ξ‖ ^ 2 ≤ 2 * (1 + |ξ| ^ 2) * (B * ‖t ξ‖) := by
        calc (1 + |ξ|) ^ 2 * ‖t ξ‖ ^ 2 ≤ (2 * (1 + |ξ| ^ 2)) * ‖t ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
          _ ≤ (2 * (1 + |ξ| ^ 2)) * (B * ‖t ξ‖) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
      nlinarith [h2, h3, h6, sq_nonneg K, mul_nonneg (sq_nonneg K) (norm_nonneg (t ξ)),
        mul_nonneg (mul_nonneg (sq_nonneg K) (norm_nonneg (t ξ))) hB0]

/-- `(𝓕 Φ)' = −2πi 𝓕(uΦ)` for Schwartz `Φ` (`Ψ = uΦ`). -/
theorem deriv_fourier_schwartz (Φ Ψ : SchwartzMap ℝ ℂ) (h : ∀ u : ℝ, Ψ u = (u : ℂ) * Φ u) (ξ : ℝ) :
    deriv (⇑(𝓕 Φ : SchwartzMap ℝ ℂ)) ξ =
      (-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ := by
  have hf : Integrable (⇑Φ) := Φ.integrable
  have hf' : Integrable (fun x : ℝ => x • Φ x) := by
    refine Ψ.integrable.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [h, Complex.real_smul]
  have := congrFun (Real.deriv_fourier hf hf') ξ
  rw [SchwartzMap.fourier_coe, this, SchwartzMap.fourier_coe]
  have e : (fun x : ℝ => (-2 * Real.pi * Complex.I * x : ℂ) • Φ x) =
      fun x => (-2 * Real.pi * Complex.I : ℂ) • Ψ x := by
    funext x
    simp only [h, smul_eq_mul]
    ring
  rw [e]
  have e2 : (fun x : ℝ => (-2 * Real.pi * Complex.I : ℂ) • Ψ x) =
      ⇑((-2 * Real.pi * Complex.I : ℂ) • Ψ) := rfl
  rw [e2, ← SchwartzMap.fourier_coe, FourierSMul.fourier_smul]
  rfl

/-! ### The Fourier-side data of a Schwartz test function -/

/-- `G = σ̄ · 𝓕Φ`. -/
def Gfun (Φ : SchwartzMap ℝ ℂ) (ξ : ℝ) : ℂ := starRingEnd ℂ (sig ξ) * (𝓕 Φ : SchwartzMap ℝ ℂ) ξ

theorem sigbar_hasDerivAt (ξ : ℝ) :
    HasDerivAt (fun x => starRingEnd ℂ (sig x))
      ((2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ)) ξ := by
  have h := (sig_hasDerivAt ξ).star
  refine h.congr_deriv ?_
  have h2 : starRingEnd ℂ (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
    rw [map_mul, map_ofNat, Complex.conj_ofReal]
  show starRingEnd ℂ (-(2 * (Real.pi : ℂ)) * Complex.I * (rho ξ : ℂ) * sig ξ) = _
  rw [map_mul, map_mul, map_mul, map_neg, h2, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem Gfun_hasDerivAt (Φ Ψ : SchwartzMap ℝ ℂ) (hΨ : ∀ u : ℝ, Ψ u = (u : ℂ) * Φ u) (ξ : ℝ) :
    HasDerivAt (Gfun Φ)
      ((2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ)) ξ := by
  have ht : HasDerivAt (⇑(𝓕 Φ : SchwartzMap ℝ ℂ))
      ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ) ξ := by
    have hd : DifferentiableAt ℝ (⇑(𝓕 Φ : SchwartzMap ℝ ℂ)) ξ :=
      ((𝓕 Φ : SchwartzMap ℝ ℂ).differentiableAt)
    have := hd.hasDerivAt
    rwa [deriv_fourier_schwartz Φ Ψ hΨ ξ] at this
  exact (sigbar_hasDerivAt ξ).mul ht

/-! ### Integrability of `G`, `G'`, `ρ G` -/

theorem norm_sigbar (ξ : ℝ) : ‖starRingEnd ℂ (sig ξ)‖ = 1 := by
  rw [RCLike.norm_conj]; exact norm_sig ξ

theorem sigbar_continuous : Continuous fun ξ => starRingEnd ℂ (sig ξ) :=
  Complex.continuous_conj.comp sig_continuous

/-- The `L¹ ∩ L²` data of `G`, `G'` and `ρ G`. -/
theorem G_data (Φ Ψ : SchwartzMap ℝ ℂ) :
    (Integrable (Gfun Φ) ∧ MemLp (Gfun Φ) 2) ∧
    (Integrable (fun ξ => (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ)) ∧
      MemLp (fun ξ => (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ)) 2) ∧
    (Integrable (fun ξ => (rho ξ : ℂ) * Gfun Φ ξ) ∧ MemLp (fun ξ => (rho ξ : ℂ) * Gfun Φ ξ) 2) := by
  obtain ⟨C, hC⟩ := abs_rho_le
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg (rho 0)).trans (hC 0)
    simpa using this
  have hρ : Continuous fun ξ => (rho ξ : ℂ) := Complex.continuous_ofReal.comp rho_continuous
  have hnr : ∀ ξ, ‖(rho ξ : ℂ)‖ ≤ C * (1 + |ξ|) := fun ξ => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC ξ
  have h1 := lin_mul_schwartz sigbar_continuous (K := 1)
    (fun ξ => by rw [norm_sigbar]; nlinarith [abs_nonneg ξ]) (𝓕 Φ : SchwartzMap ℝ ℂ)
  have hr1 : Continuous fun ξ => (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) *
      starRingEnd ℂ (sig ξ) := by
    have := hρ.mul sigbar_continuous
    exact (continuous_const.mul continuous_const |>.mul hρ |>.mul sigbar_continuous)
  have h2 := lin_mul_schwartz hr1 (K := 2 * Real.pi * C)
    (fun ξ => by
      have e : ‖(2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ)‖ =
          2 * Real.pi * ‖(rho ξ : ℂ)‖ := by
        simp [norm_sig, abs_of_pos Real.pi_pos]
      rw [e]
      have := hnr ξ
      nlinarith [Real.pi_pos]) (𝓕 Φ : SchwartzMap ℝ ℂ)
  have hr2 : Continuous fun ξ => starRingEnd ℂ (sig ξ) * (-2 * Real.pi * Complex.I : ℂ) :=
    sigbar_continuous.mul continuous_const
  have h3 := lin_mul_schwartz hr2 (K := 2 * Real.pi)
    (fun ξ => by
      have e : ‖starRingEnd ℂ (sig ξ) * (-2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        simp [norm_sig, abs_of_pos Real.pi_pos]
      rw [e]
      nlinarith [Real.pi_pos, abs_nonneg ξ]) (𝓕 Ψ : SchwartzMap ℝ ℂ)
  have hr3 : Continuous fun ξ => (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) := hρ.mul sigbar_continuous
  have h4 := lin_mul_schwartz hr3 (K := C)
    (fun ξ => by
      rw [norm_mul, norm_sigbar, mul_one]; exact hnr ξ) (𝓕 Φ : SchwartzMap ℝ ℂ)
  refine ⟨h1, ?_, ?_⟩
  · have e : (fun ξ => (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ)) =
        fun ξ => ((2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ)) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
          (starRingEnd ℂ (sig ξ) * (-2 * Real.pi * Complex.I : ℂ)) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ := by
      funext ξ; ring
    rw [e]
    exact ⟨h2.1.add h3.1, h2.2.add h3.2⟩
  · have e : (fun ξ => (rho ξ : ℂ) * Gfun Φ ξ) =
        fun ξ => ((rho ξ : ℂ) * starRingEnd ℂ (sig ξ)) * (𝓕 Φ : SchwartzMap ℝ ℂ) ξ := by
      funext ξ; unfold Gfun; ring
    rw [e]
    exact h4

/-! ### The weak boxed identity for a Schwartz test function -/

theorem adjoint_Sarch_Fi (x : L2R) :
    Fi (ContinuousLinearMap.adjoint Sarch x) = Mult isMult_sig.conj (Fi x) := by
  unfold Sarch
  rw [adjoint_Mop, Fi_Mop]

theorem boxed_pairing (Φ Ψ : SchwartzMap ℝ ℂ) (hΨ : ∀ u : ℝ, Ψ u = (u : ℂ) * Φ u)
    {f g k : L2R} (h : HasPos f g) (hk : HasArch f k) :
    inner ℂ (Φ.toLp 2) (Sarch (g + k)) = inner ℂ (Ψ.toLp 2) (Sarch f) := by
  obtain ⟨⟨hG1, hG2⟩, ⟨hD1, hD2⟩, ⟨hR1, hR2⟩⟩ := G_data Φ Ψ
  have hGd : Differentiable ℝ (Gfun Φ) := fun ξ => (Gfun_hasDerivAt Φ Ψ hΨ ξ).differentiableAt
  have hderiv : ∀ ξ, deriv (Gfun Φ) ξ =
      (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ) :=
    fun ξ => (Gfun_hasDerivAt Φ Ψ hΨ ξ).deriv
  have hdE : deriv (Gfun Φ) = fun ξ =>
      (2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * starRingEnd ℂ (sig ξ) *
          (𝓕 Φ : SchwartzMap ℝ ℂ) ξ +
        starRingEnd ℂ (sig ξ) * ((-2 * Real.pi * Complex.I : ℂ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ) :=
    funext hderiv
  have hD1' : Integrable (deriv (Gfun Φ)) := by rw [hdE]; exact hD1
  have hD2' : MemLp (deriv (Gfun Φ)) 2 := by rw [hdE]; exact hD2
  set gL : L2R := hG2.toLp (Gfun Φ) with hgL
  set dL : L2R := hD2'.toLp (deriv (Gfun Φ)) with hdL
  set rL : L2R := hR2.toLp (fun ξ => (rho ξ : ℂ) * Gfun Φ ξ) with hrL
  -- the adjoint of S_arch on Φ and on Ψ
  have hF1 : Fi (ContinuousLinearMap.adjoint Sarch (Φ.toLp 2)) = gL := by
    have e : Fi (Φ.toLp 2) = (𝓕 Φ : SchwartzMap ℝ ℂ).toLp 2 := SchwartzMap.toLp_fourier_eq Φ
    rw [adjoint_Sarch_Fi, e]
    refine Lp.ext ?_
    filter_upwards [Mult_ae isMult_sig.conj ((𝓕 Φ : SchwartzMap ℝ ℂ).toLp 2),
      (𝓕 Φ : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume, hG2.coeFn_toLp] with ξ e1 e2 e3
    rw [e1, e3]
    simp only [e2]
    rfl
  have hψ : ContinuousLinearMap.adjoint Sarch (Φ.toLp 2) = Fi.symm gL := by
    rw [← hF1, Fi.symm_apply_apply]
  -- the position part and the archimedean part of `S^* (uΦ)`
  have hpos := hasPos_of_deriv hG1 hG2 hGd hD1' hD2'
  have hF2 : ContinuousLinearMap.adjoint Sarch (Ψ.toLp 2) =
      (Complex.I / (2 * Real.pi : ℂ)) • Fi.symm dL + Fi.symm rL := by
    apply Fi.injective
    rw [adjoint_Sarch_Fi, map_add, map_smul, Fi.apply_symm_apply, Fi.apply_symm_apply]
    have e : Fi (Ψ.toLp 2) = (𝓕 Ψ : SchwartzMap ℝ ℂ).toLp 2 := SchwartzMap.toLp_fourier_eq Ψ
    rw [e]
    refine Lp.ext ?_
    filter_upwards [Mult_ae isMult_sig.conj ((𝓕 Ψ : SchwartzMap ℝ ℂ).toLp 2),
      (𝓕 Ψ : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume,
      Lp.coeFn_add ((Complex.I / (2 * Real.pi : ℂ)) • dL) rL,
      Lp.coeFn_smul (Complex.I / (2 * Real.pi : ℂ)) dL, hD2'.coeFn_toLp, hR2.coeFn_toLp] with
      ξ e1 e2 e3 e4 e5 e6
    rw [e1, e3, Pi.add_apply, e4, Pi.smul_apply, e5, e6, e2, hderiv ξ]
    simp only [smul_eq_mul, Gfun]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (starRingEnd ℂ (sig ξ) * (𝓕 Ψ : SchwartzMap ℝ ℂ) ξ -
      starRingEnd ℂ (sig ξ) * (𝓕 Φ : SchwartzMap ℝ ℂ) ξ * (rho ξ : ℂ)) * hI
  have harch : inner ℂ (Fi.symm rL) f = inner ℂ (Fi.symm gL) k := by
    rw [← Fi.inner_map_map (Fi.symm rL) f, ← Fi.inner_map_map (Fi.symm gL) k,
      Fi.apply_symm_apply, Fi.apply_symm_apply, MeasureTheory.L2.inner_def,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hR2.coeFn_toLp, hG2.coeFn_toLp, hk] with ξ e1 e2 e3
    rw [e1, e2, e3]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, hψ, hF2,
    inner_add_left, inner_add_right, hasPos_pairing h hpos, harch]

/-- **Headline 3.** `HasPos f g ∧ HasArch f k → HasPos (S_arch f) (S_arch (g + k))`, i.e.
`S_arch^* U S_arch = U + H_arch` on `D = Dom U ∩ Dom H_arch`. -/
theorem hasPos_Sarch {f g k : L2R} (h : HasPos f g) (hk : HasArch f k) :
    HasPos (Sarch f) (Sarch (g + k)) := by
  refine hasPos_of_testFunctions fun φ hφ hcs => ?_
  have hc1 : HasCompactSupport (fun u : ℝ => (φ u : ℂ)) :=
    hcs.comp_left (g := Complex.ofReal) (by simp)
  have hs1 : ContDiff ℝ ∞ (fun u : ℝ => (φ u : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hc2 : HasCompactSupport (fun u : ℝ => (u : ℂ) * (φ u : ℂ)) := hc1.mul_left
  have hs2 : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ) * (φ u : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_id).mul hs1
  set Φ : SchwartzMap ℝ ℂ := hc1.toSchwartzMap hs1 with hΦ
  set Ψ : SchwartzMap ℝ ℂ := hc2.toSchwartzMap hs2 with hΨ
  have hΦu : ∀ u, Φ u = (φ u : ℂ) := fun u => rfl
  have hΨu : ∀ u, Ψ u = (u : ℂ) * Φ u := fun u => rfl
  have key := boxed_pairing Φ Ψ hΨu h hk
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at key
  have i1 := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (Φ.toLp 2) (Sarch (g + k))
  have i2 := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (Ψ.toLp 2) (Sarch f)
  have e1 : ∀ᵐ u : ℝ ∂volume, inner ℂ (((Φ.toLp 2 : L2R) : ℝ → ℂ) u) (((Sarch (g + k) : L2R) : ℝ → ℂ) u) =
      (φ u : ℂ) * ((Sarch (g + k) : L2R) : ℝ → ℂ) u := by
    filter_upwards [Φ.coeFn_toLp 2 volume] with u e
    simp only [RCLike.inner_apply, e, hΦu, Complex.conj_ofReal]
    ring
  have e2 : ∀ᵐ u : ℝ ∂volume, inner ℂ (((Ψ.toLp 2 : L2R) : ℝ → ℂ) u) (((Sarch f : L2R) : ℝ → ℂ) u) =
      (φ u : ℂ) * ((u : ℂ) * ((Sarch f : L2R) : ℝ → ℂ) u) := by
    filter_upwards [Ψ.coeFn_toLp 2 volume] with u e
    simp only [RCLike.inner_apply, e, hΨu, hΦu, map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae e1, integral_congr_ae e2] at key
  have i1' := i1.congr e1
  have i2' := i2.congr e2
  have : ∫ u, φ u • (((Sarch (g + k) : L2R) : ℝ → ℂ) u - (u : ℂ) * ((Sarch f : L2R) : ℝ → ℂ) u) = 0 := by
    have e3 : (fun u : ℝ => φ u • (((Sarch (g + k) : L2R) : ℝ → ℂ) u -
        (u : ℂ) * ((Sarch f : L2R) : ℝ → ℂ) u)) =
        fun u => (φ u : ℂ) * ((Sarch (g + k) : L2R) : ℝ → ℂ) u -
          (φ u : ℂ) * ((u : ℂ) * ((Sarch f : L2R) : ℝ → ℂ) u) := by
      funext u
      rw [Complex.real_smul]
      ring
    rw [e3, integral_sub i1' i2', key, sub_self]
  exact this

/-! ### The boxed identity `S_M^* U S_M − U = H_arch − P_M^{lag}` -/

/-- Every Fourier multiplier preserves the relation `HasArch`. -/
theorem Mop_hasArch {m : ℝ → ℂ} (hm : IsMult m) {f k : L2R} (h : HasArch f k) :
    HasArch (Mop hm f) (Mop hm k) := by
  unfold HasArch at h ⊢
  have e1 := Mult_ae hm (Fi k)
  have e2 := Mult_ae hm (Fi f)
  filter_upwards [h, e1, e2] with ξ h1 h2 h3
  rw [Fi_Mop, h2, h1, Fi_Mop, h3]
  ring

theorem inner_Sarch (a b : L2R) : inner ℂ (Sarch a) (Sarch b) = inner ℂ a b := by
  have := ContinuousLinearMap.adjoint_inner_left Sarch b (Sarch a)
  rw [← this]
  have h1 : ContinuousLinearMap.adjoint Sarch (Sarch a) = a := by
    have := congrArg (fun T : L2R →L[ℂ] L2R => T a) adjoint_Sarch_mul
    simpa using this
  rw [h1]

theorem inner_SM (M : ℕ) (a b : L2R) : inner ℂ (GppScattProduct.SM M a) (GppScattProduct.SM M b) =
    inner ℂ a b := by
  have := ContinuousLinearMap.adjoint_inner_left (GppScattProduct.SM M) b (GppScattProduct.SM M a)
  rw [← this]
  have h1 : ContinuousLinearMap.adjoint (GppScattProduct.SM M) (GppScattProduct.SM M a) = a := by
    have := congrArg (fun T : L2R →L[ℂ] L2R => T a) (GppScattProduct.SM_unitary M).1
    simpa using this
  rw [h1]

/-- **Headline 4 (the boxed identity).** With `S_M = S_arch ∘ S_M^{pr}`:
`HasPos f g ∧ HasArch f k → HasPos (S_M f) (S_M (g + k − P_M^{lag} f))` and `S_M` preserves
`HasArch`, i.e. `S_M^* U S_M − U = H_arch − P_M^{lag}` on `D`, in relation form. -/
theorem boxed_SM (M : ℕ) {f g k : L2R} (h : HasPos f g) (hk : HasArch f k) :
    HasPos (Sarch (GppScattProduct.SM M f))
        (Sarch (GppScattProduct.SM M (g + k - GppCommStabLag.PM M f))) ∧
      HasArch (Sarch (GppScattProduct.SM M f)) (Sarch (GppScattProduct.SM M k)) := by
  have h1 := GppScattProduct.wigner_smith_SM M h
  have hk' : HasArch (GppScattProduct.SM M f) (GppScattProduct.SM M k) := by
    rw [GppFourierPrime.SM_eq_Mop]
    exact Mop_hasArch _ hk
  refine ⟨?_, Sarch_hasArch hk'⟩
  have := hasPos_Sarch h1 hk'
  have e : GppScattProduct.SM M (g - GppCommStabLag.PM M f) + GppScattProduct.SM M k =
      GppScattProduct.SM M (g + k - GppCommStabLag.PM M f) := by
    rw [← map_add]
    congr 1
    abel
  rwa [e] at this

/-- **The quadratic-form identity.** `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = ⟪f, H_arch f⟫ − ⟪f, P_M^{lag} f⟫`. -/
theorem boxed_quadratic (M : ℕ) {f g k y : L2R} (h : HasPos f g) (hk : HasArch f k)
    (hy : HasPos (Sarch (GppScattProduct.SM M f)) y) :
    inner ℂ (Sarch (GppScattProduct.SM M f)) y - inner ℂ f g =
      inner ℂ f k - inner ℂ f (GppCommStabLag.PM M f) := by
  have h4 := (boxed_SM M h hk).1
  rw [hy.unique h4, inner_Sarch, inner_SM, inner_sub_right, inner_add_right]
  ring

/-- **Vacuum intertwining.** `S_M (E_M^* h^∨) = E_M h`. -/
theorem boxed_vacuum (M : ℕ) :
    Sarch (GppScattProduct.SM M
        (ContinuousLinearMap.adjoint (GppScattProduct.EM M) (refl GppSieveRate.hV))) =
      GppScattProduct.EM M GppSieveRate.hV := by
  have e : GppScattProduct.SM M
      (ContinuousLinearMap.adjoint (GppScattProduct.EM M) (refl GppSieveRate.hV)) =
      GppScattProduct.EM M (refl GppSieveRate.hV) :=
    ContinuousLinearMap.ext_iff.mp (GppScattProduct.SM_mul_adjoint_EM M) (refl GppSieveRate.hV)
  have c : Sarch (GppScattProduct.EM M (refl GppSieveRate.hV)) =
      GppScattProduct.EM M (Sarch (refl GppSieveRate.hV)) :=
    ContinuousLinearMap.ext_iff.mp (Sarch_comm_EM M) (refl GppSieveRate.hV)
  rw [e, c, Sarch_refl_h]

/-- **Stabilization of the time delay.** For `f` with `AutoVanish L f`, the quadratic-form increment
`⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = ⟪f, H_arch f⟫ − ⟪f, P_M^{lag} f⟫` does not depend on `M ≥ ⌊e^L⌋`. -/
theorem boxed_stabilization {L : ℝ} {f g k : L2R} (hf : GppCommStabLag.AutoVanish L f)
    (h : HasPos f g) (hk : HasArch f k) {M M' : ℕ} (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M')
    {y y' : L2R} (hy : HasPos (Sarch (GppScattProduct.SM M f)) y)
    (hy' : HasPos (Sarch (GppScattProduct.SM M' f)) y') :
    inner ℂ (Sarch (GppScattProduct.SM M' f)) y' - inner ℂ f g =
      inner ℂ (Sarch (GppScattProduct.SM M f)) y - inner ℂ f g := by
  rw [boxed_quadratic M' h hk hy', boxed_quadratic M h hk hy,
    GppCommStabLag.inner_PM_stable hf hM hMM']

end GppScattBoxed
