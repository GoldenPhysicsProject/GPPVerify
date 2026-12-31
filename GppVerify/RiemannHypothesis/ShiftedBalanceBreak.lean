/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ActualBalanceLimit
import Mathlib.Tactic

/-!
# Shifted balance break

Literal scope: scaled norm term, zero balance.
-/

namespace GppShiftedBalanceBreak

open GppArithmeticReflection GppWeilLadder

/-- Shrinking the norm term breaks zero balance. -/
theorem shifted_negative {S : Finset ℝ} (f : ℝ → ℝ) {c : ℝ}
    (hW : 0 < GppPrimePacket.energy S)
    (hc : c ^ 2 < 1)
    (h0 : GppHardyBalance.balance (GppPrimePacket.energy S)
      (poleTerm (autocorr f)) (primeSide (autocorr f)) = 0) :
    GppHardyBalance.balance (c ^ 2 * GppPrimePacket.energy S)
      (poleTerm (autocorr f)) (primeSide (autocorr f)) < 0 := by
  rw [GppHardyBalance.balance_scaling, h0]
  have : (c ^ 2 - 1) * GppPrimePacket.energy S < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hW
  linarith

end GppShiftedBalanceBreak

#print axioms GppShiftedBalanceBreak.shifted_negative
