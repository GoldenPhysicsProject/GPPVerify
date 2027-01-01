/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.TestClassSupport
import GppVerify.RiemannHypothesis.WeilSupportLadder
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity
import Mathlib.Tactic

/-!
# Actual test summability wiring

Test function has support bound
(`test_function_hasSupportIn`), so actual `primeSide`
terms summable (`primeSide_term_summable_of_test`) and
`primeSide` equals finite truncation
(`primeSide_eq_finite_of_test`).  Autocorrelation
doubles support, so same holds actual Weil test input
(`primeSide_autocorr_term_summable`).  Heuristic
reading: prime side finite sum actual test class;
positivity remains named obligation.  Heuristic
reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

open ArithmeticFunction

namespace GppActualTestSummability

/-- Test function supported in some interval. -/
theorem test_function_hasSupportIn {g : ℝ → ℝ}
    (hg : GppMeyerSpectralWeil.IsTestFunction g) :
    ∃ R : ℝ, GppWeilLadder.HasSupportIn g R :=
  GppTestClassSupport.test_function_support_bound hg

/-- Actual primeSide terms summable for test function. -/
theorem primeSide_term_summable_of_test {g : ℝ → ℝ}
    (hg : GppMeyerSpectralWeil.IsTestFunction g) :
    Summable fun n : ℕ =>
      (Λ n / Real.sqrt n) *
        (g (Real.log n) + g (-(Real.log n))) := by
  obtain ⟨R, hR⟩ := test_function_hasSupportIn hg
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌈Real.exp R⌉₊ + 1)) fun n hn => ?_
  have hnN : ⌈Real.exp R⌉₊ < n := by
    by_contra h
    push Not at h
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hnexp : Real.exp R < n := by
    calc Real.exp R ≤ ⌈Real.exp R⌉₊ := Nat.le_ceil _
      _ < n := by exact_mod_cast hnN
  have hlog : R < Real.log n := by
    have hn0 : (0 : ℝ) < n :=
      lt_trans (Real.exp_pos _) hnexp
    rw [Real.lt_log_iff_exp_lt hn0]
    exact hnexp
  exact GppWeilLadder.primeSide_term_eq_zero hR hlog

/-- Actual primeSide finite truncation for test function. -/
theorem primeSide_eq_finite_of_test {g : ℝ → ℝ}
    (hg : GppMeyerSpectralWeil.IsTestFunction g) :
    ∃ N : ℕ, GppWeilLadder.primeSide g =
      ∑ n ∈ Finset.range N,
        (Λ n / Real.sqrt n) *
          (g (Real.log n) + g (-(Real.log n))) := by
  obtain ⟨R, hR⟩ := test_function_hasSupportIn hg
  refine ⟨⌈Real.exp R⌉₊ + 1, ?_⟩
  unfold GppWeilLadder.primeSide
  refine tsum_eq_sum fun n hn => ?_
  have hnN : ⌈Real.exp R⌉₊ < n := by
    by_contra h
    push Not at h
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hnexp : Real.exp R < n := by
    calc Real.exp R ≤ ⌈Real.exp R⌉₊ := Nat.le_ceil _
      _ < n := by exact_mod_cast hnN
  have hlog : R < Real.log n := by
    have hn0 : (0 : ℝ) < n :=
      lt_trans (Real.exp_pos _) hnexp
    rw [Real.lt_log_iff_exp_lt hn0]
    exact hnexp
  exact GppWeilLadder.primeSide_term_eq_zero hR hlog

/-- Autocorrelation primeSide terms summable. -/
theorem primeSide_autocorr_term_summable {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    Summable fun n : ℕ =>
      (Λ n / Real.sqrt n) *
        (GppArithmeticReflection.autocorr f (Real.log n) +
          GppArithmeticReflection.autocorr f
            (-(Real.log n))) := by
  obtain ⟨R, hR⟩ := test_function_hasSupportIn hf
  have hsupp : GppWeilLadder.HasSupportIn
      (GppArithmeticReflection.autocorr f) (2 * R) := by
    have h := GppWeilLadder.convolution_hasSupportIn
      (g := f) (L := 2 * R) (by
        intro y hy
        apply hR
        have : (2 * R) / 2 = R := by ring
        rwa [this] at hy)
    exact h
  refine summable_of_ne_finset_zero
    (s := Finset.range (⌈Real.exp (2 * R)⌉₊ + 1))
    fun n hn => ?_
  have hnN : ⌈Real.exp (2 * R)⌉₊ < n := by
    by_contra h
    push Not at h
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hnexp : Real.exp (2 * R) < n := by
    calc Real.exp (2 * R) ≤ ⌈Real.exp (2 * R)⌉₊ :=
          Nat.le_ceil _
      _ < n := by exact_mod_cast hnN
  have hlog : 2 * R < Real.log n := by
    have hn0 : (0 : ℝ) < n :=
      lt_trans (Real.exp_pos _) hnexp
    rw [Real.lt_log_iff_exp_lt hn0]
    exact hnexp
  exact GppWeilLadder.primeSide_term_eq_zero hsupp hlog

end GppActualTestSummability

end

#print axioms GppActualTestSummability.test_function_hasSupportIn
#print axioms GppActualTestSummability.primeSide_term_summable_of_test
#print axioms GppActualTestSummability.primeSide_eq_finite_of_test
#print axioms GppActualTestSummability.primeSide_autocorr_term_summable
