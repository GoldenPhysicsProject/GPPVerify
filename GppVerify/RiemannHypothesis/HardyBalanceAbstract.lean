/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ScalarDebtBalance
import Mathlib.Tactic

/-!
# Pole-broken balance, abstract

Literal scope: reals `W P D`, balance `W + P - D`.
-/

namespace GppHardyBalance

/-- Balance. -/
def balance (W P D : ℝ) : ℝ := W + P - D

theorem balance_nonneg_iff {W P D : ℝ} :
    0 ≤ balance W P D ↔ D ≤ W + P := by
  unfold balance
  constructor <;> intro h <;> linarith

theorem balance_eq_debt {W P D : ℝ} :
    balance W P D = GppScalarDebt.debt (W + P) D := rfl

/-- Zero debt: balance is norm plus pole. -/
theorem balance_zero_debt (W P : ℝ) :
    balance W P 0 = W + P := by
  unfold balance
  ring

/-- Scaling norm term: balance shifts by `(c^2-1)W`. -/
theorem balance_scaling (W P D c : ℝ) :
    balance (c ^ 2 * W) P D = balance W P D + (c ^ 2 - 1) * W := by
  unfold balance
  ring

end GppHardyBalance

#print axioms GppHardyBalance.balance_nonneg_iff
#print axioms GppHardyBalance.balance_scaling
