/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.WeilPrimeForm
import GppVerify.RiemannHypothesis.ExplicitFormulaAssembly
import GppVerify.RiemannHypothesis.PinCelestialWindowCore

/-!
# The stabilized time delay equals the Weil form on a real test function

For a real test function `f` vanishing outside `[−L/2, L/2]` and `M` with no prime in `(M, e^L)`
(`NoPrimeGap M L`; `M ≥ ⌊e^L⌋` is the special case `noPrimeGap_of_floor_le`), with
`g = autocorr f` and `f_L2 = schw hf`:

* `inner_arch_sub_PM`: `⟪f, H_arch f⟫ − ⟪f, P_M^{lag} f⟫ = weilForm g − poleTerm g`,
  from `WeilArchForm.exists_hasArch` (`⟪f, H_arch f⟫ = archimedeanTerm g`),
  `WeilPrimeForm.inner_PM_eq_primeSide` (`⟪f, P_M f⟫ = primeSide g`) and the definition
  `weilForm g = poleTerm g + archimedeanTerm g − primeSide g`.
* `inner_arch_sub_PM_zeroSum`: with the explicit formula, this is
  `Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)`.
* `timeDelay_eq_zeroSum`: with the boxed identity, the Wigner–Smith time delay is that same
  number: `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)`.
-/

open scoped ContDiff InnerProductSpace
open MeasureTheory GppAlphaHalfShift GppCommStabPosition GppCommStabLag GppMeyerSpectralWeil
  GppWeilArchForm GppArithmeticReflection GppArchScattering GppFourierPrime GppScattBoxed
  GppXiZeroCounting GppWeilCriterion GppWeilPrimeForm

noncomputable section

namespace GppScattWeil

/-- `HasArch` determines `k` uniquely. -/
theorem hasArch_unique {f k k' : L2R} (h : HasArch f k) (h' : HasArch f k') : k = k' := by
  apply Fi.injective
  exact Lp.ext (h.trans h'.symm)

/-- **`⟪f, H_arch f⟫ − ⟪f, P_M f⟫ = weilForm g − poleTerm g`.** -/
theorem inner_arch_sub_PM {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((weilForm (autocorr f) - poleTerm (autocorr f) : ℝ) : ℂ) := by
  obtain ⟨k0, hk0, hin⟩ := exists_hasArch hf
  rw [hasArch_unique hk hk0, hin, inner_PM_eq_primeSide hf hsupp hM]
  unfold weilForm
  push_cast
  ring

/-- **With the explicit formula.** `⟪f, H_arch f⟫ − ⟪f, P_M f⟫ = Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)`. -/
theorem inner_arch_sub_PM_zeroSum {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ) -
        2 * (spectralTransform f 1 * spectralTransform f 0) := by
  rw [inner_arch_sub_PM hf hsupp hM hk, Complex.ofReal_sub,
    (GppExplicitFormulaAssembly.explicit_formula_zeroSum hf).2, GppPacketPairing.poleTerm_autocorr hf]

/-- **On the pole-neutral core** the pole term is absent. -/
theorem inner_arch_sub_PM_poleKilled {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) (hpk : GppPacketPairing.PoleKilled f) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ := by
  rw [inner_arch_sub_PM_zeroSum hf hsupp hM hk, hpk.1, zero_mul, mul_zero, sub_zero]

/-- The Schwartz function `u ↦ u f(u)` of a real test function. -/
def posSchw {f : ℝ → ℝ} (hf : IsTestFunction f) : SchwartzMap ℝ ℂ :=
  (HasCompactSupport.mul_left (f := fun u : ℝ => (u : ℂ))
      (hf.2.comp_left (g := Complex.ofReal) (by simp) :
        HasCompactSupport (fun u : ℝ => (f u : ℂ)))).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul
      (Complex.ofRealCLM.contDiff.comp hf.1))

/-- The position image `u · f` of a real test function, as an element of `L²(ℝ)`. -/
def posVec {f : ℝ → ℝ} (hf : IsTestFunction f) : L2R := (posSchw hf).toLp 2

/-- **`HasPos f_L2 (u · f)`.** A real test function lies in the domain of the position operator
`U`, with image `posVec hf = u · f`. -/
theorem hasPos_posVec {f : ℝ → ℝ} (hf : IsTestFunction f) :
    HasPos ((schw hf).toLp 2) (posVec hf) := by
  unfold HasPos posVec
  filter_upwards [(posSchw hf).coeFn_toLp 2 volume, (schw hf).coeFn_toLp 2 volume] with u e1 e2
  rw [e1, e2, schw_apply]
  rfl

/-- **The stabilized time delay is the Weil form.** For a real test function `f` vanishing outside
`[−L/2, L/2]`, `NoPrimeGap M L` (e.g. `M ≥ ⌊e^L⌋`), and `k` with `HasArch f_L2 k` (`k = H_arch f`), the composite
`S_M = Sarch ∘ SM M` (`SM M` the prime part only) satisfies `HasPos (S_M f) y` for
`y = S_M (u f + k − P_M^{lag} f)`, and
`⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)`
with `⟪f, U f⟫ = ⟪f, u f⟫` and `ĝ = spectralTransform (autocorr f)`. The functions are real, so
the conjugate-linearity of `inner` in its first argument plays no role. -/
theorem timeDelay_eq_zeroSum {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    HasPos (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
        (Sarch (GppScattProduct.SM M (posVec hf + k - PM M ((schw hf).toLp 2)))) ∧
      inner ℂ (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
          (Sarch (GppScattProduct.SM M (posVec hf + k - PM M ((schw hf).toLp 2)))) -
          inner ℂ ((schw hf).toLp 2) (posVec hf) =
        (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ) -
          2 * (spectralTransform f 1 * spectralTransform f 0) := by
  have hg := hasPos_posVec hf
  have hy := (boxed_SM M hg hk).1
  refine ⟨hy, ?_⟩
  rw [boxed_quadratic M hg hk hy]
  exact inner_arch_sub_PM_zeroSum hf hsupp hM hk

/-- **On the pole-neutral core** the time delay is the zero sum itself. -/
theorem timeDelay_eq_zeroSum_poleKilled {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) (hpk : GppPacketPairing.PoleKilled f) :
    HasPos (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
        (Sarch (GppScattProduct.SM M (posVec hf + k - PM M ((schw hf).toLp 2)))) ∧
      inner ℂ (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
          (Sarch (GppScattProduct.SM M (posVec hf + k - PM M ((schw hf).toLp 2)))) -
          inner ℂ ((schw hf).toLp 2) (posVec hf) =
        ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ := by
  obtain ⟨hy, h⟩ := timeDelay_eq_zeroSum hf hsupp hM hk
  exact ⟨hy, by rw [h, hpk.1, zero_mul, mul_zero, sub_zero]⟩

/-- Floor-hypothesis form of `inner_arch_sub_PM_zeroSum`, kept as a corollary. -/
theorem inner_arch_sub_PM_zeroSum_of_floor {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : ⌊Real.exp L⌋₊ ≤ M) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ) -
        2 * (spectralTransform f 1 * spectralTransform f 0) :=
  inner_arch_sub_PM_zeroSum hf hsupp (noPrimeGap_of_floor_le hM) hk

/-- **Agreement with the tree's window core.** On `WindowCore` (`L < log 2`, no prime visible) the
quadratic form of `H_arch` is the tree's `arithmeticForm`. -/
theorem inner_arch_eq_arithmeticForm (f : GppPinCelestial.WindowCore) :
    ∃ k : L2R, HasArch ((schw f.2.1).toLp 2) k ∧
      inner ℂ ((schw f.2.1).toLp 2) k = ((GppPinCelestial.arithmeticForm f : ℝ) : ℂ) := by
  obtain ⟨k, hk, hin⟩ := exists_hasArch f.2.1
  refine ⟨k, hk, ?_⟩
  rw [hin, GppPinCelestial.arithmeticForm, GppWindowCancellation.archNeg_add_archFar f.2.1,
    GppArchimedeanFrequencySplit.archimedeanTerm_autocorr_eq f.2.1]
  congr 2

end GppScattWeil
