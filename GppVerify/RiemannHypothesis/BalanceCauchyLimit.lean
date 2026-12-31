/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CauchyLimitDebt
import GppVerify.RiemannHypothesis.BalanceLimit
import Mathlib.Tactic

/-!
# Balance Cauchy limit

Literal scope: Cauchy packet energies, fixed `P D`.
-/

open Filter Topology

namespace GppBalanceCauchyLimit

/-- Cauchy energies give a convergent balance. -/
theorem exists_balance_limit {S : ℕ → Finset ℝ} (P D : ℝ)
    (hc : CauchySeq (fun n => GppPrimePacket.energy (S n))) :
    ∃ L, Tendsto (fun n =>
        GppHardyBalance.balance (GppPrimePacket.energy (S n)) P D)
        atTop (nhds (GppHardyBalance.balance L P D)) ∧ 0 ≤ L := by
  obtain ⟨L, hL, -, hLnn⟩ :=
    GppCauchyLimitDebt.exists_limit_debt 0 hc
  exact ⟨L, GppBalanceLimit.balance_tendsto hL, hLnn⟩

end GppBalanceCauchyLimit

#print axioms GppBalanceCauchyLimit.exists_balance_limit
