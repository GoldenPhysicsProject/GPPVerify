/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ShiftedBalanceBreak
import Mathlib.Tactic

/-!
# F-theta balance break

Literal scope: `c = exp (-θ)`, `θ > 0`, zero balance.
-/

namespace GppFThetaBalanceBreak

open GppArithmeticReflection GppWeilLadder

/-- Positive shift breaks zero balance. -/
theorem ftheta_negative {S : Finset ℝ} (f : ℝ → ℝ) {θ : ℝ}
    (hθ : 0 < θ)
    (hW : 0 < GppPrimePacket.energy S)
    (h0 : GppHardyBalance.balance (GppPrimePacket.energy S)
      (poleTerm (autocorr f)) (primeSide (autocorr f)) = 0) :
    GppHardyBalance.balance
      ((Real.exp (-θ)) ^ 2 * GppPrimePacket.energy S)
      (poleTerm (autocorr f)) (primeSide (autocorr f)) < 0 := by
  apply GppShiftedBalanceBreak.shifted_negative f hW _ h0
  have h1 : Real.exp (-θ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h2 : 0 < Real.exp (-θ) := Real.exp_pos _
  nlinarith

end GppFThetaBalanceBreak

#print axioms GppFThetaBalanceBreak.ftheta_negative
