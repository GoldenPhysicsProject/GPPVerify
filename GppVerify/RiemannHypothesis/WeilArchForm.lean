/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattBoxed
import GppVerify.RiemannHypothesis.ECorrSewingSelector

/-!
# The archimedean form of a real test function in `L²(ℝ)`

For a real test function `f` (`C^∞`, compact support) let `S_f = shiftedSchwartz hf (1/2)` be its
Schwartz representative in `L²(ℝ; ℂ)`. The archimedean term of the autocorrelation of `f` is the
quadratic form of the multiplier `ρ̄(2π·)` on the Fourier side:

* `archimedeanTerm_eq_integral`: `archimedeanTerm (autocorr f) = ∫ ρ(ξ) ‖𝓕 S_f(ξ)‖² dξ`, from
  `archimedeanTerm_autocorr_eq`, `hline f r = 𝓕 S_f (−r/2π)`, `ρ(−r/2π) = ρ̄(−r) = ρ̄(r)` and the
  substitution `ξ = −r/2π`.
Conventions: `h_f(r) = hline f r = ∫ f(u) e^{iru} du = 𝓕 S_f(−r/2π)` and `ρ(ξ) = ρ̄(2πξ)` with
`ρ̄(r) = Re ψ(1/4 + ir/2) − log π`, exactly as in `archimedeanTerm_autocorr_eq`; `f` is real, so the
conjugate-linearity of `inner` in its first argument plays no role.

* `exists_hasArch`: `S_f` has a `HasArch` partner `k = F⁻¹(ρ · 𝓕 S_f)` in `L²`, and
  `⟪S_f, k⟫ = archimedeanTerm (autocorr f)`.
-/

open scoped ContDiff
open MeasureTheory FourierTransform GppAlphaHalfShift GppFourierMult GppFourierPrime GppCommStabPosition
  GppArchVacuum GppArchScattering GppScattBoxed GppMeyerSpectralWeil GppArchimedeanId
  GppExplicitFormulaE1 GppArchimedeanFrequencySplit

noncomputable section

namespace GppWeilArchForm

/-- The Schwartz representative of a real test function. -/
def schw {f : ℝ → ℝ} (hf : IsTestFunction f) : SchwartzMap ℝ ℂ := shiftedSchwartz hf (1 / 2)

theorem schw_apply {f : ℝ → ℝ} (hf : IsTestFunction f) (u : ℝ) : schw hf u = (f u : ℂ) := by
  show shifted f (1 / 2) u = _
  simp [shifted]

theorem hline_eq_schw {f : ℝ → ℝ} (hf : IsTestFunction f) (r : ℝ) :
    hline f r = (𝓕 (schw hf)) (-r / (2 * Real.pi)) :=
  hline_eq_fourier hf r

theorem rho_neg_div {r : ℝ} :
    rho (-r / (2 * Real.pi)) = (Complex.digamma (zq (-r))).re - Real.log Real.pi := by
  unfold rho
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have : aex (-(-r / (2 * Real.pi))) = zq (-r) := by
    unfold aex zq
    push_cast
    field_simp
    ring
  rw [this]

/-- **The archimedean term is the multiplier form.** For a real test function `f`,
`archimedeanTerm (autocorr f) = ∫ ρ(ξ) ‖𝓕 S_f(ξ)‖² dξ`. -/
theorem archimedeanTerm_eq_integral {f : ℝ → ℝ} (hf : IsTestFunction f) :
    GppArchimedeanFloor.archimedeanTerm (GppArithmeticReflection.autocorr f) =
      ∫ ξ : ℝ, rho ξ * ‖(𝓕 (schw hf)) ξ‖ ^ 2 := by
  rw [archimedeanTerm_autocorr_eq hf]
  set H : ℝ → ℝ := fun ξ => rho ξ * ‖(𝓕 (schw hf)) ξ‖ ^ 2 with hH
  have hpt : ∀ r : ℝ, ‖hline f r‖ ^ 2 * ((Complex.digamma (zq r)).re - Real.log Real.pi) =
      H (-r / (2 * Real.pi)) := by
    intro r
    have h1 : (Complex.digamma (zq r)).re - Real.log Real.pi =
        (Complex.digamma (zq (-r))).re - Real.log Real.pi := by
      have := GppECorrSewingSelector.rhoBar_even r
      unfold GppPacketPairing.rhoBar at this
      exact this.symm
    rw [h1, hH]
    simp only
    rw [rho_neg_div, hline_eq_schw hf]
    ring
  have hfun : (fun r : ℝ => ‖hline f r‖ ^ 2 * ((Complex.digamma (zq r)).re - Real.log Real.pi)) =
      fun r => (fun ξ => H (-ξ)) ((1 / (2 * Real.pi)) * r) := by
    funext r
    rw [hpt r]
    congr 1
    ring
  rw [hfun, Measure.integral_comp_mul_left (fun ξ => H (-ξ)) (1 / (2 * Real.pi)),
    integral_neg_eq_self H volume]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [smul_eq_mul, abs_of_pos (by positivity)]
  field_simp

/-- **`H_arch` on a real test function.** `S_f ∈ L²` has a `HasArch` partner `k = F⁻¹(ρ · 𝓕 S_f)`,
and `⟪S_f, k⟫ = archimedeanTerm (autocorr f)`. -/
theorem exists_hasArch {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ∃ k : L2R, HasArch ((schw hf).toLp 2) k ∧
      inner ℂ ((schw hf).toLp 2) k =
        ((GppArchimedeanFloor.archimedeanTerm (GppArithmeticReflection.autocorr f) : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ := abs_rho_le
  set t : SchwartzMap ℝ ℂ := 𝓕 (schw hf) with ht
  have hr : Continuous (fun ξ : ℝ => (rho ξ : ℂ)) := Complex.continuous_ofReal.comp rho_continuous
  have hK : ∀ ξ : ℝ, ‖(rho ξ : ℂ)‖ ≤ C * (1 + |ξ|) := fun ξ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC ξ
  obtain ⟨h1, h2⟩ := lin_mul_schwartz hr hK t
  set kk : L2R := h2.toLp (fun ξ => (rho ξ : ℂ) * t ξ) with hkk
  have hFt : Fi ((schw hf).toLp 2) = t.toLp 2 := SchwartzMap.toLp_fourier_eq (schw hf)
  have hFk : Fi (Fi.symm kk) = kk := Fi.apply_symm_apply kk
  refine ⟨Fi.symm kk, ?_, ?_⟩
  · unfold HasArch
    rw [hFk, hFt]
    filter_upwards [h2.coeFn_toLp, t.coeFn_toLp 2 volume] with ξ e1 e2
    rw [hkk, e1, e2]
  · rw [← Fi.inner_map_map, hFk, hFt, MeasureTheory.L2.inner_def]
    have e : ∀ᵐ ξ : ℝ ∂volume, inner ℂ ((t.toLp 2 : L2R) ξ) (kk ξ) =
        (((rho ξ * ‖t ξ‖ ^ 2 : ℝ)) : ℂ) := by
      filter_upwards [h2.coeFn_toLp, t.coeFn_toLp 2 volume] with ξ e1 e2
      rw [hkk, e1, e2]
      simp only [RCLike.inner_apply]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [integral_congr_ae e, integral_complex_ofReal (f := fun a => rho a * ‖t a‖ ^ 2),
      archimedeanTerm_eq_integral hf]

end GppWeilArchForm
