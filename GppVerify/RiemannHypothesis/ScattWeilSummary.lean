/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattWeil
import GppVerify.RiemannHypothesis.BoxedScattSummary

/-!
# Summary: the stabilized time delay is the Weil form on a real test function

For a real test function `f` (`C^∞`, compact support) vanishing outside `[−L/2, L/2]`, `g = f ⋆ f̃`
(`autocorr f`) and `M` with no prime in `(M, e^L)` (`GppWeilPrimeForm.NoPrimeGap M L`; this holds for
`M ≥ ⌊e^L⌋`, and also at the endpoint `p = e^L`), in `L²(ℝ)` with `f_L2 = schw hf`:

1. `arch_form`: `f_L2` has a partner `k` with `HasArch f_L2 k` (`H_arch f = F⁻¹(ρ̄(2π·) 𝓕f)`), and
   `⟪f, H_arch f⟫ = archimedeanTerm g`.
2. `prime_form`: `⟪f, P_M^{lag} f⟫ = primeSide g`, the sum over prime powers of
   `Λ(n)/√n (g(log n) + g(−log n))`.
3. `arch_sub_prime`: `⟪f, H_arch f⟫ − ⟪f, P_M^{lag} f⟫ = Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)`, via the
   explicit formula of the tree; on `PoleKilled f` it is the zero sum `Σ_ρ m(ρ) ĝ(ρ)`.
4. `time_delay`: with the boxed identity, `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫` is that same number, for the
   composite `S_M = Sarch ∘ SM M` (`SM M` is the prime part only; the archimedean term enters through
   `Sarch`), with `y = S_M (u f + k − P_M^{lag} f)` and `u f = posVec hf` (`has_pos`).
5. `window_core_agreement`: on the tree's `WindowCore` (`L < log 2`) the form of `H_arch` is
   `arithmeticForm`.

The identity relates two finite-dimensional-in-`f` quadratic forms. It makes no statement about the
sign of the zero sum; the conventions are those of `archimedeanTerm_autocorr_eq`
(`h_f(r) = ∫ f(u) e^{iru} du`, factor `1/2π`) and `poleTerm_autocorr` (`f̂(s) = spectralTransform f s`);
`f` is real, so the conjugate-linearity of `inner` in its first argument plays no role; positivity of `Σ_ρ m(ρ) ĝ(ρ)` on the pole-neutral core is the Weil criterion
of `GppExplicitFormulaChain`. No zero of `ζ` and no reflection positivity enters as an input.
-/

open scoped ContDiff InnerProductSpace
open GppAlphaHalfShift GppCommStabPosition GppCommStabLag GppMeyerSpectralWeil GppWeilArchForm
  GppArithmeticReflection GppArchScattering GppXiZeroCounting GppWeilCriterion

noncomputable section

namespace GppScattWeilSummary

theorem arch_form {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ∃ k : L2R, HasArch ((schw hf).toLp 2) k ∧
      inner ℂ ((schw hf).toLp 2) k =
        ((GppArchimedeanFloor.archimedeanTerm (autocorr f) : ℝ) : ℂ) :=
  exists_hasArch hf

theorem prime_form {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : GppWeilPrimeForm.NoPrimeGap M L) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) :=
  GppWeilPrimeForm.inner_PM_eq_primeSide hf hsupp hM

theorem arch_sub_prime {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : GppWeilPrimeForm.NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ) -
        2 * (spectralTransform f 1 * spectralTransform f 0) :=
  GppScattWeil.inner_arch_sub_PM_zeroSum hf hsupp hM hk

theorem time_delay {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : GppWeilPrimeForm.NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    HasPos (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
        (Sarch (GppScattProduct.SM M (GppScattWeil.posVec hf + k - PM M ((schw hf).toLp 2)))) ∧
      inner ℂ (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
          (Sarch (GppScattProduct.SM M (GppScattWeil.posVec hf + k - PM M ((schw hf).toLp 2)))) -
          inner ℂ ((schw hf).toLp 2) (GppScattWeil.posVec hf) =
        (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ) -
          2 * (spectralTransform f 1 * spectralTransform f 0) :=
  GppScattWeil.timeDelay_eq_zeroSum hf hsupp hM hk

theorem time_delay_poleKilled {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : GppWeilPrimeForm.NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) (hpk : GppPacketPairing.PoleKilled f) :
    HasPos (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
        (Sarch (GppScattProduct.SM M (GppScattWeil.posVec hf + k - PM M ((schw hf).toLp 2)))) ∧
      inner ℂ (Sarch (GppScattProduct.SM M ((schw hf).toLp 2)))
          (Sarch (GppScattProduct.SM M (GppScattWeil.posVec hf + k - PM M ((schw hf).toLp 2)))) -
          inner ℂ ((schw hf).toLp 2) (GppScattWeil.posVec hf) =
        ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ :=
  GppScattWeil.timeDelay_eq_zeroSum_poleKilled hf hsupp hM hk hpk

theorem has_pos {f : ℝ → ℝ} (hf : IsTestFunction f) :
    HasPos ((schw hf).toLp 2) (GppScattWeil.posVec hf) :=
  GppScattWeil.hasPos_posVec hf

theorem window_core_agreement (f : GppPinCelestial.WindowCore) :
    ∃ k : L2R, HasArch ((schw f.2.1).toLp 2) k ∧
      inner ℂ ((schw f.2.1).toLp 2) k = ((GppPinCelestial.arithmeticForm f : ℝ) : ℂ) :=
  GppScattWeil.inner_arch_eq_arithmeticForm f

end GppScattWeilSummary
