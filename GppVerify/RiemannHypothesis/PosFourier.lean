/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.FourierPrime
import GppVerify.RiemannHypothesis.CommStabPosition

/-!
# The position relation in Fourier variables

On `L²(ℝ)` with `F = Lp.fourierTransformₗᵢ ℝ ℂ`, `𝓕f(ξ) = ∫ e^{-2πiξu} f(u) du`:

* `fourier_fourier : F (F f) = Θ f` and `fourierInv_eq : F⁻¹ = Θ ∘ F`;
* `hasPos_pairing`: `HasPos f g → HasPos ψ ψ' → ⟪ψ', f⟫ = ⟪ψ, g⟫`;
* `hasPos_of_pairing`: if `⟪u φ, h⟫ = ⟪φ, y⟫` for every real `φ ∈ C_c^∞(ℝ)` (with `φ`, `uφ` in `L²`),
  then `HasPos h y`; this is the position-space form of the weak criterion and needs no
  distribution theory on the Fourier side;
* `hasPos_of_deriv`: if `G ∈ C¹(ℝ)` with `G, G' ∈ L¹ ∩ L²`, then `ψ = F⁻¹ G` satisfies
  `HasPos ψ ((i/2π) F⁻¹ G')`, i.e. `𝓕(u ψ) = (i/2π) G'` (the derivative law `𝓕(f') = 2πiξ 𝓕 f`
  read through the inverse).
-/

noncomputable section

namespace GppPosFourier

open scoped ContDiff
open MeasureTheory FourierTransform GppAlphaHalfShift GppFourierMult GppFourierPrime
  GppCommStabPosition

/-- `F (F s) = s(−·)` on Schwartz functions. -/
theorem fourier_fourier_schwartz (s : SchwartzMap ℝ ℂ) (x : ℝ) :
    ((𝓕 (𝓕 s : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) : ℝ → ℂ) x = s (-x) := by
  have h0 : (𝓕⁻ (𝓕 s : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) = s :=
    FourierTransform.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ) s
  have h : ((𝓕⁻ (𝓕 s : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) : ℝ → ℂ) (-x) = s (-x) := by
    rw [h0]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at h
  rw [SchwartzMap.fourier_coe (𝓕 s : SchwartzMap ℝ ℂ)]
  exact h

/-- **`F ∘ F = Θ` on `L²(ℝ)`.** -/
theorem fourier_fourier (f : L2R) : Fi (Fi f) = refl f := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hg : Continuous fun x : L2R => Fi (Fi x) := Fi.continuous.comp Fi.continuous
  have hh : Continuous fun x : L2R => refl x := refl.continuous
  have := hd.equalizer hg hh (funext fun s => by
    show Fi (Fi (s.toLp 2)) = refl (s.toLp 2)
    have e : ∀ t : SchwartzMap ℝ ℂ, Fi (t.toLp 2) = (𝓕 t : SchwartzMap ℝ ℂ).toLp 2 :=
      fun t => SchwartzMap.toLp_fourier_eq t
    rw [e, e, refl_toLp]
    refine Lp.ext ?_
    filter_upwards [(𝓕 (𝓕 s : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume,
      (reflS s).coeFn_toLp 2 volume] with u e1 e2
    rw [e1, e2]
    exact fourier_fourier_schwartz s u)
  exact congrFun this f

theorem Fi_symm_eq (f : L2R) : Fi.symm f = refl (Fi f) := by
  apply Fi.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  show f = (𝓕 (refl (Fi f) : L2R) : L2R)
  rw [fourier_refl]
  show f = refl (Fi (Fi f))
  rw [fourier_fourier, refl_refl]

/-- Pairing form of the position relation. -/
theorem hasPos_pairing {f g ψ ψ' : L2R} (h : HasPos f g) (hψ : HasPos ψ ψ') :
    inner ℂ ψ' f = inner ℂ ψ g := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, hψ] with u e1 e2
  rw [e1, e2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **Test-function criterion in position space.** If `∫ φ (y − u h) = 0` for every real smooth
compactly supported `φ`, then `HasPos h y`. -/
theorem hasPos_of_testFunctions {h y : L2R}
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ u, φ u • ((y : ℝ → ℂ) u - (u : ℂ) * (h : ℝ → ℂ) u) = 0) : HasPos h y := by
  have hy : LocallyIntegrable (y : ℝ → ℂ) volume := (Lp.memLp y).locallyIntegrable (by norm_num)
  have hh : LocallyIntegrable (h : ℝ → ℂ) volume := (Lp.memLp h).locallyIntegrable (by norm_num)
  have huh : LocallyIntegrable (fun u : ℝ => (u : ℂ) * (h : ℝ → ℂ) u) volume :=
    hh.continuous_mul Complex.continuous_ofReal
  have hw := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hy.sub huh)
    (fun g hg hs => by simpa using H g hg hs)
  unfold HasPos
  filter_upwards [hw] with u e
  simpa [sub_eq_zero] using e

/-- The inverse `L²` transform of `G ∈ L¹ ∩ L²` is the reflected Fourier integral. -/
theorem fourierInv_ae {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ((Fi.symm (h2.toLp G) : L2R) : ℝ → ℂ) =ᵐ[volume] fun u => (𝓕 G) (-u) := by
  rw [Fi_symm_eq]
  have e1 := GppPlancherelPointwise.lpFourier_eq_fourierIntegral h1 h2
  have e2 : ∀ᵐ u : ℝ ∂volume, ((Fi (h2.toLp G) : L2R) : ℝ → ℂ) (-u) = (𝓕 G) (-u) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae e1
  filter_upwards [refl_ae (Fi (h2.toLp G)), e2] with u a b
  rw [a, b]

/-- **The derivative law, read through the inverse transform.** If `G ∈ C¹(ℝ)` with
`G, G' ∈ L¹ ∩ L²`, then `ψ = F⁻¹ G` satisfies `u ψ = (i/2π) F⁻¹ G'`, i.e. `𝓕(u ψ) = (i/2π) G'`. -/
theorem hasPos_of_deriv {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2)
    (hd : Differentiable ℝ G) (h1' : Integrable (deriv G)) (h2' : MemLp (deriv G) 2) :
    HasPos (Fi.symm (h2.toLp G))
      ((Complex.I / (2 * Real.pi : ℂ)) • Fi.symm (h2'.toLp (deriv G))) := by
  unfold HasPos
  have e1 := fourierInv_ae h1 h2
  have e2 := fourierInv_ae h1' h2'
  filter_upwards [e1, e2, Lp.coeFn_smul (Complex.I / (2 * Real.pi : ℂ))
    (Fi.symm (h2'.toLp (deriv G)))] with u a b c
  rw [c, Pi.smul_apply, b, a, Real.fourier_deriv h1 hd h1']
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  have : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(u : ℂ) * (𝓕 G) (-u)) * this

end GppPosFourier
