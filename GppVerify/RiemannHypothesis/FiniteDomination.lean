/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeSideFiniteBalance
import GppVerify.RiemannHypothesis.RungZeroPositivity
import Mathlib.Tactic

/-!
# Finite domination bound

Finite prime sum dominated by coefficient sum times
twice autocorrelation peak
(`finite_prime_sum_le_peak`), so explicit bound below
pole plus archimedean gives Weil nonnegativity
(`weil_nonneg_of_finite_domination`).  Heuristic
reading: domination checkable finite inequality;
verifying bound actual packets positivity named
obligation.  Heuristic reading: shifted control fails
prime-lag matching earlier, at prime step.
-/

noncomputable section

open ArithmeticFunction
open scoped ContDiff

namespace GppFiniteDomination

open GppArithmeticReflection

/-- Finite prime sum peak bound. -/
theorem finite_prime_sum_le_peak {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (Λ n / Real.sqrt n) *
          (autocorr f (Real.log n) +
            autocorr f (-(Real.log n))) ≤
      (∑ n ∈ Finset.range N, Λ n / Real.sqrt n) *
        (2 * autocorr f 0) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  have hcoeff : 0 ≤ Λ n / Real.sqrt n :=
    div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have h1 : autocorr f (Real.log n) ≤ autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  have h2 : autocorr f (-(Real.log n)) ≤
      autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  have hsum : autocorr f (Real.log n) +
      autocorr f (-(Real.log n)) ≤
      2 * autocorr f 0 := by linarith
  calc (Λ n / Real.sqrt n) *
        (autocorr f (Real.log n) +
          autocorr f (-(Real.log n)))
      ≤ (Λ n / Real.sqrt n) * (2 * autocorr f 0) :=
        mul_le_mul_of_nonneg_left hsum hcoeff
    _ = (Λ n / Real.sqrt n) * (2 * autocorr f 0) := rfl

/-- Explicit finite domination gives Weil sign. -/
theorem weil_nonneg_of_finite_domination
    {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f)
    (hdom : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, Λ n / Real.sqrt n) *
          (2 * autocorr f 0) ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f)) :
    0 ≤ weilForm (autocorr f) := by
  obtain ⟨N, hN⟩ :=
    GppPrimeSideFiniteBalance.weilForm_autocorr_nonneg_iff_finite
      hf
  rw [hN]
  exact le_trans (finite_prime_sum_le_peak hf N)
    (hdom N)

/-- Domination at truncation range suffices. -/
theorem weil_nonneg_of_domination_at_range
    {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    ∃ N : ℕ,
      ((∑ n ∈ Finset.range N, Λ n / Real.sqrt n) *
          (2 * autocorr f 0) ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f)) →
      0 ≤ weilForm (autocorr f) := by
  obtain ⟨N, hN⟩ :=
    GppPrimeSideFiniteBalance.weilForm_autocorr_nonneg_iff_finite
      hf
  refine ⟨N, fun hdom => ?_⟩
  rw [hN]
  exact le_trans (finite_prime_sum_le_peak hf N) hdom

end GppFiniteDomination

end

#print axioms GppFiniteDomination.finite_prime_sum_le_peak
#print axioms GppFiniteDomination.weil_nonneg_of_finite_domination
#print axioms GppFiniteDomination.weil_nonneg_of_domination_at_range
