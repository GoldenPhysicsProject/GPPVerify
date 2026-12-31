/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CauchyTail
import GppVerify.RiemannHypothesis.DebtLimit
import GppVerify.RiemannHypothesis.ApproxResolvent
import Mathlib.Tactic

/-!
# Cauchy limit debt

Literal scope: Cauchy packet energies, scalar `s`.
-/

open Filter Topology

namespace GppCauchyLimitDebt

/-- Cauchy energies converge and debt converges. -/
theorem exists_limit_debt {S : ℕ → Finset ℝ} (s : ℝ)
    (hc : CauchySeq (fun n => GppPrimePacket.energy (S n))) :
    ∃ L, Tendsto (fun n => GppPrimePacket.energy (S n))
        atTop (nhds L) ∧
      Tendsto (fun n =>
        GppScalarDebt.debt s (GppPrimePacket.energy (S n)))
        atTop (nhds (GppScalarDebt.debt s L)) ∧ 0 ≤ L := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, GppDebtLimit.debt_tendsto hL, ?_⟩
  exact GppApproxResolvent.limit_nonneg
    (fun n => GppPrimePacket.energy_nonneg (S n)) hL

end GppCauchyLimitDebt

#print axioms GppCauchyLimitDebt.exists_limit_debt
