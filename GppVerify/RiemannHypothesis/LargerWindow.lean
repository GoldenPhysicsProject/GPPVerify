/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualDomination
import Mathlib.Tactic

/-!
# Larger window, first prime visible

Window `L < log 3`: actual Weil form pole plus
archimedean minus single prime-two term
(`weil_larger_window_eq`), sign exactly that term
dominated (`weil_larger_window_nonneg_iff`).
Heuristic reading: first prime rung finite domination
one term; verifying domination larger windows
positivity named obligation.  Heuristic reading:
shifted control fails prime-lag matching earlier, at
prime step.
-/

noncomputable section

open ArithmeticFunction
open scoped ContDiff

namespace GppLargerWindow

open GppArithmeticReflection

/-- Prime-two term. -/
def primeTwoTerm (f : ℝ → ℝ) : ℝ :=
  (Real.log 2 / Real.sqrt 2) *
    (autocorr f (Real.log 2) +
      autocorr f (-(Real.log 2)))

/-- Larger window Weil form one prime term. -/
theorem weil_larger_window_eq {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 3) :
    weilForm (autocorr f) =
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm
          (autocorr f) - primeTwoTerm f := by
  have hN : L < Real.log ((2 : ℕ) + 1) := by
    norm_num at hL ⊢
    exact hL
  rw [weilForm_eq_truncation hsupp hN]
  congr 1
  simp [Finset.sum_range_succ, primeTwoTerm,
    vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)]

/-- Larger window sign iff one-term domination. -/
theorem weil_larger_window_nonneg_iff
    {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 3) :
    0 ≤ weilForm (autocorr f) ↔
      primeTwoTerm f ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f) := by
  rw [weil_larger_window_eq hsupp hL, sub_nonneg]

/-- Peak bound prime-two term. -/
theorem primeTwoTerm_le_peak {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    primeTwoTerm f ≤
      (Real.log 2 / Real.sqrt 2) *
        (2 * autocorr f 0) := by
  unfold primeTwoTerm
  have hcoeff : 0 ≤ Real.log 2 / Real.sqrt 2 :=
    div_nonneg (Real.log_nonneg (by norm_num))
      (Real.sqrt_nonneg _)
  have h1 : autocorr f (Real.log 2) ≤ autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  have h2 : autocorr f (-(Real.log 2)) ≤
      autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  exact mul_le_mul_of_nonneg_left
    (by linarith) hcoeff

end GppLargerWindow

end

#print axioms GppLargerWindow.weil_larger_window_eq
#print axioms GppLargerWindow.weil_larger_window_nonneg_iff
#print axioms GppLargerWindow.primeTwoTerm_le_peak
