/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualTestSummability
import Mathlib.Tactic

/-!
# Actual primeSide finite balance

Autocorrelation primeSide equals finite sum
(`primeSide_autocorr_eq_finite`), so actual Weil form
is pole plus archimedean minus finite prime sum
(`weilForm_autocorr_eq_finite_balance`), nonnegative
exactly when finite prime sum dominated
(`weilForm_autocorr_nonneg_iff_finite`).  Heuristic
reading: balance finite inequality actual test class;
domination itself positivity named obligation.
Heuristic reading: shifted control fails prime-lag
matching earlier, at prime step.
-/

noncomputable section

open ArithmeticFunction

namespace GppPrimeSideFiniteBalance

open GppArithmeticReflection

/-- Autocorrelation primeSide finite sum. -/
theorem primeSide_autocorr_eq_finite {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    ∃ N : ℕ, GppWeilLadder.primeSide (autocorr f) =
      ∑ n ∈ Finset.range N,
        (Λ n / Real.sqrt n) *
          (autocorr f (Real.log n) +
            autocorr f (-(Real.log n))) := by
  obtain ⟨R, hR⟩ :=
    GppActualTestSummability.test_function_hasSupportIn hf
  have hsupp : GppWeilLadder.HasSupportIn
      (autocorr f) (2 * R) := by
    have h := GppWeilLadder.convolution_hasSupportIn
      (g := f) (L := 2 * R) (by
        intro y hy
        apply hR
        have hhalf : (2 * R) / 2 = R := by ring
        rwa [hhalf] at hy)
    exact h
  refine ⟨⌈Real.exp (2 * R)⌉₊ + 1, ?_⟩
  unfold GppWeilLadder.primeSide
  refine tsum_eq_sum fun n hn => ?_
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

/-- Actual Weil form finite balance. -/
theorem weilForm_autocorr_eq_finite_balance
    {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    ∃ N : ℕ, weilForm (autocorr f) =
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm (autocorr f) -
        ∑ n ∈ Finset.range N,
          (Λ n / Real.sqrt n) *
            (autocorr f (Real.log n) +
              autocorr f (-(Real.log n))) := by
  obtain ⟨N, hN⟩ := primeSide_autocorr_eq_finite hf
  exact ⟨N, by unfold weilForm; rw [hN]⟩

/-- Weil nonnegativity iff finite prime domination. -/
theorem weilForm_autocorr_nonneg_iff_finite
    {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    ∃ N : ℕ, (0 ≤ weilForm (autocorr f) ↔
      ∑ n ∈ Finset.range N,
          (Λ n / Real.sqrt n) *
            (autocorr f (Real.log n) +
              autocorr f (-(Real.log n))) ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f)) := by
  obtain ⟨N, hN⟩ :=
    weilForm_autocorr_eq_finite_balance hf
  refine ⟨N, ?_⟩
  rw [hN]
  constructor <;> intro h <;> linarith

end GppPrimeSideFiniteBalance

end

#print axioms GppPrimeSideFiniteBalance.primeSide_autocorr_eq_finite
#print axioms GppPrimeSideFiniteBalance.weilForm_autocorr_eq_finite_balance
#print axioms GppPrimeSideFiniteBalance.weilForm_autocorr_nonneg_iff_finite
