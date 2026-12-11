/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.RiemannCFTCharacter
import GppVerify.RiemannHypothesis.BTSigmaSpectralTransform

/-!
# Theorem 7, item 2: Weil positivity ⇔ the line; semi-local = global

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5), §5.
Statement source: blueprint 2A (`weil_count_iff_line`), L2.0
(`strip_of_riemannHypothesis`), L2.0', 2B (`semilocal_count`), 2C
(`weil_positive`). 2A/2B unconditional; 2C conditional on `hRH`.
-/

open Complex Set MeasureTheory ArithmeticFunction

namespace GppRiemannCFTThm7

open GppMeyerSpectralWeil GppWeilCriterion GppArithmeticReflection
  GppWeilLadder GppArchimedeanFloor

/-- 2A. Weil positivity iff every nontrivial zero is on the line. -/
theorem weil_count_iff_line :
    ArithmeticReflectionPositivity ↔ ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 :=
  GppBTSigmaSpectralTransform.arp_iff_rh_strip

/-- L2.0. Mathlib's `RiemannHypothesis` puts every nontrivial zero on the line. -/
theorem strip_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 := by
  intro ρ hρ
  obtain ⟨hz, h0, h1⟩ := hρ
  have hρ1 : ρ ≠ 1 := fun h => by simp [h] at h1
  have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp at hre
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact hRH ρ hz htriv hρ1

/-- L2.0'. `RiemannHypothesis` is the strip statement. -/
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔ ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 :=
  ⟨strip_of_riemannHypothesis, GppBTSigmaSpectralTransform.riemannHypothesis_of_strip⟩

/-- 2C. Weil positivity, conditional on `hRH`. -/
theorem weil_positive (hRH : RiemannHypothesis) :
    ArithmeticReflectionPositivity :=
  weil_count_iff_line.mpr (strip_of_riemannHypothesis hRH)

/-- 2B (`semilocal_count`). On tests supported in `[-L/2, L/2]` with
`L < log (N+1)`, the global Weil form is the semi-local form with
`S = {∞} ∪ {p ≤ N}`: primes outside `S` cannot see it. -/
theorem semilocal_count {f : ℝ → ℝ} (_hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {N : ℕ}
    (hN : L < Real.log (N + 1)) :
    weilForm (autocorr f) = poleTerm (autocorr f) + archimedeanTerm (autocorr f) -
      ∑ n ∈ Finset.range (N + 1),
        (Λ n / Real.sqrt n) * (autocorr f (Real.log n) + autocorr f (-(Real.log n))) := by
  have hsupp' : HasSupportIn (autocorr f) L := convolution_hasSupportIn hsupp
  unfold weilForm
  rw [primeSide_eq_truncation hsupp' hN]

/-- Corollary. The semi-local form is nonnegative on its window, given `hRH`. -/
theorem semilocal_positive (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {N : ℕ}
    (hN : L < Real.log (N + 1)) :
    0 ≤ poleTerm (autocorr f) + archimedeanTerm (autocorr f) -
      ∑ n ∈ Finset.range (N + 1),
        (Λ n / Real.sqrt n) * (autocorr f (Real.log n) + autocorr f (-(Real.log n))) := by
  rw [← semilocal_count hf hsupp hN]
  exact weil_positive hRH f hf.1 hf.2

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.weil_count_iff_line
#print axioms GppRiemannCFTThm7.strip_of_riemannHypothesis
#print axioms GppRiemannCFTThm7.weil_positive
#print axioms GppRiemannCFTThm7.semilocal_count
