/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceTermwiseLimit
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity
import Mathlib.Tactic

/-!
# Actual balance limit

Literal scope: prime packet energies, explicit `f`, pole and prime side.
-/

namespace GppActualBalanceLimit

open GppArithmeticReflection GppWeilLadder

/-- Actual pole/debt balance, termwise to limit. -/
theorem exists_actual_balance_nonneg {S : ℕ → Finset ℝ}
    (f : ℝ → ℝ)
    (hc : CauchySeq (fun n => GppPrimePacket.energy (S n)))
    (h : ∀ n, 0 ≤ GppHardyBalance.balance
      (GppPrimePacket.energy (S n))
      (poleTerm (autocorr f)) (primeSide (autocorr f))) :
    ∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧ 0 ≤ L :=
  GppBalanceTermwiseLimit.exists_balance_nonneg _ _ hc h

end GppActualBalanceLimit

#print axioms GppActualBalanceLimit.exists_actual_balance_nonneg
