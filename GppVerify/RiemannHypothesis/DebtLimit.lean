/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PacketLimit
import GppVerify.RiemannHypothesis.ScalarDebtBalance
import Mathlib.Tactic

/-!
# Debt limit

Literal scope: energy sequence converging to `L`, scalar `s`.
-/

open Filter Topology

namespace GppDebtLimit

/-- Debt converges to scalar minus limit energy. -/
theorem debt_tendsto {S : ℕ → Finset ℝ} {L s : ℝ}
    (hlim : Tendsto (fun n => GppPrimePacket.energy (S n))
      atTop (nhds L)) :
    Tendsto (fun n =>
      GppScalarDebt.debt s (GppPrimePacket.energy (S n)))
      atTop (nhds (GppScalarDebt.debt s L)) :=
  tendsto_const_nhds.sub hlim

/-- Limit debt nonneg exactly when limit energy is covered. -/
theorem limit_debt_nonneg_iff {L s : ℝ} :
    0 ≤ GppScalarDebt.debt s L ↔ L ≤ s :=
  GppScalarDebt.debt_nonneg_iff

end GppDebtLimit

#print axioms GppDebtLimit.debt_tendsto
#print axioms GppDebtLimit.limit_debt_nonneg_iff
