/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BoundaryFluxDictionary
import Mathlib.Tactic

/-!
# Balance iff

Literal scope: packet, pole and prime side of explicit `f`.
-/

namespace GppBalanceIff

open GppArithmeticReflection GppWeilLadder

/-- Nonnegative balance is prime side covered. -/
theorem balance_nonneg_iff (S : Finset ℝ) (f : ℝ → ℝ) :
    0 ≤ GppHardyBalance.balance (GppPrimePacket.energy S)
        (poleTerm (autocorr f)) (primeSide (autocorr f)) ↔
      primeSide (autocorr f) ≤
        (∑ p ∈ S, GppWavePacket.Ψ S p ^ 2) +
          poleTerm (autocorr f) := by
  rw [GppBoundaryFluxDictionary.balance_eq]
  constructor <;> intro h <;> linarith

end GppBalanceIff

#print axioms GppBalanceIff.balance_nonneg_iff
