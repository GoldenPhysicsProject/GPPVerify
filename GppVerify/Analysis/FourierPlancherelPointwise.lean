import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Pointwise Plancherel: the `L²` Fourier transform agrees with the Fourier integral on `L¹ ∩ L²`

Mathlib builds `Lp.fourierTransformₗᵢ` by extension from Schwartz functions and records only that it
agrees with `𝓕` on `𝓢`. This file proves the missing identification: for `f ∈ L¹ ∩ L²`, the class
`Lp.fourierTransformₗᵢ (f.toLp)` is a.e. the pointwise Fourier integral `𝓕 f`.

Proof (duality): both sides pair against every Schwartz `s` in the same way
(`⟪𝓕 f, s⟫ = ⟪f, 𝓕⁻ s⟫`, by Fubini on the `L¹` side and unitarity on the `L²` side); smooth compactly
supported real `s` separate locally integrable functions.

Nothing here assumes any hypothesis; no sorry, no axiom.
-/

open MeasureTheory FourierTransform SchwartzMap ComplexInnerProductSpace
open scoped ContDiff

namespace GppPlancherelPointwise

/-- `L¹` side of the duality: `∫ ⟪𝓕 f, s⟫ = ∫ ⟪f, 𝓕⁻ s⟫` for integrable `f`, Schwartz `s`. -/
theorem integral_inner_fourier_L1 {f : ℝ → ℂ} (hf : Integrable f) (s : 𝓢(ℝ, ℂ)) :
    ∫ ξ, inner ℂ (𝓕 f ξ) (s ξ) = ∫ x, inner ℂ (f x) (𝓕⁻ s x) := by
  simpa [fourierInv_coe] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (innerSL ℂ : ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ)
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf s.integrable

/-- `L²` side of the duality: for `F ∈ L²` and Schwartz `s`,
`∫ ⟪(𝓕 F)(ξ), s ξ⟫ = ∫ ⟪F x, 𝓕⁻ s x⟫`, by unitarity of the `L²` Fourier transform. -/
theorem integral_inner_fourier_L2 (F : Lp ℂ 2 (volume : Measure ℝ)) (s : 𝓢(ℝ, ℂ)) :
    ∫ ξ, inner ℂ ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ) (s ξ) =
      ∫ x, inner ℂ (F x) (𝓕⁻ s x) := by
  have h1 : inner ℂ (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) (s.toLp 2) =
      ∫ ξ, inner ℂ ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ) (s ξ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [s.coeFn_toLp 2 volume] with x hx
    rw [hx]
  have h2 : inner ℂ F ((𝓕⁻ s).toLp 2) = ∫ x, inner ℂ (F x) (𝓕⁻ s x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ s).coeFn_toLp 2 volume] with x hx
    rw [hx]
  have h3 : s.toLp 2 = 𝓕 ((𝓕⁻ s).toLp 2 : Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [SchwartzMap.toLp_fourier_eq, FourierInvPair.fourier_fourierInv_eq]
  rw [← h1, ← h2, h3, Lp.inner_fourier_eq]

/-- **Pointwise Plancherel.** For `f ∈ L¹ ∩ L²`, the `L²` Fourier transform of `f` agrees almost
everywhere with the Fourier integral `𝓕 f`. -/
theorem lpFourier_eq_fourierIntegral {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  set a : ℝ → ℂ := ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) with ha
  have haL : LocallyIntegrable a volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hbc : Continuous (𝓕 f) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf1
  have hbL : LocallyIntegrable (𝓕 f) volume := hbc.locallyIntegrable
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • a x ∂volume = ∫ x, g x • 𝓕 f x ∂volume := by
    intro g hg hgs
    let s : 𝓢(ℝ, ℂ) := (hgs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have hs : ∀ x, s x = (g x : ℂ) := fun _ => rfl
    have hL2 := integral_inner_fourier_L2 (hf2.toLp f) s
    have hL1 := integral_inner_fourier_L1 hf1 s
    have hae : ∀ᵐ x ∂volume, (hf2.toLp f : ℝ → ℂ) x = f x := hf2.coeFn_toLp
    have hrhs : ∫ x, inner ℂ ((hf2.toLp f : Lp ℂ 2 (volume : Measure ℝ)) x) (𝓕⁻ s x) =
        ∫ x, inner ℂ (f x) (𝓕⁻ s x) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    have hEq : ∫ ξ, inner ℂ (a ξ) (s ξ) = ∫ ξ, inner ℂ (𝓕 f ξ) (s ξ) := by
      rw [ha, hL2, hrhs, hL1]
    have hinner : ∀ z : ℂ, ∀ x, inner ℂ z (s x) = (g x : ℂ) * starRingEnd ℂ z := by
      intro z x
      rw [hs]
      simp [inner]
    simp only [hinner] at hEq
    have hc := congrArg (starRingEnd ℂ) hEq
    simpa [Complex.real_smul, ← integral_conj] using hc
  exact ae_eq_of_integral_contDiff_smul_eq haL hbL key

/-- **Plancherel for `L¹ ∩ L²`, pointwise form.** The Fourier integral of `f ∈ L¹ ∩ L²` lies in
`L²` with the same `L²` norm. -/
theorem fourierIntegral_memLp_eLpNorm {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have h := lpFourier_eq_fourierIntegral hf1 hf2
  refine ⟨(Lp.memLp (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq h, ?_⟩
  rw [← eLpNorm_congr_ae h, ← Lp.enorm_def]
  calc ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))‖ₑ = ‖hf2.toLp f‖ₑ := by
        simp only [← ofReal_norm, Lp.norm_fourier_eq]
    _ = eLpNorm f 2 volume := by
        rw [Lp.enorm_def]
        exact eLpNorm_congr_ae hf2.coeFn_toLp

end GppPlancherelPointwise
