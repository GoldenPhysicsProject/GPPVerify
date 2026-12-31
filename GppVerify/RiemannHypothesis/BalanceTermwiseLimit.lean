/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CauchyLimitDebt
import GppVerify.RiemannHypothesis.BalanceLimit
import Mathlib.Tactic

/-!
# Balance termwise limit

Literal scope: Cauchy packet energies, fixed `P D`.
-/

namespace GppBalanceTermwiseLimit

/-- Termwise nonnegative balance, nonnegative limit. -/
theorem exists_balance_nonneg {S : ℕ → Finset ℝ} (P D : ℝ)
    (hc : CauchySeq (fun n => GppPrimePacket.energy (S n)))
    (h : ∀ n, 0 ≤ GppHardyBalance.balance
      (GppPrimePacket.energy (S n)) P D) :
    ∃ L, 0 ≤ GppHardyBalance.balance L P D ∧ 0 ≤ L := by
  obtain ⟨L, hL, -, hLnn⟩ :=
    GppCauchyLimitDebt.exists_limit_debt 0 hc
  exact ⟨L, GppBalanceLimit.balance_limit_nonneg hL h, hLnn⟩

end GppBalanceTermwiseLimit

#print axioms GppBalanceTermwiseLimit.exists_balance_nonneg
