/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.TailEnergyExplicit
import Mathlib.Tactic

/-!
# Tail iff

Literal scope: finite packets above one.
-/

namespace GppTailIff

/-- Small explicit tail is small energy tail. -/
theorem tail_lt_iff {S T : Finset ℝ} {ε : ℝ}
    (hT : ∀ p ∈ T, 1 < p) :
    (∑ p ∈ T \ S, (Real.log p) ^ 2 / p) < ε ↔
      GppPrimePacket.energy (T \ S) < ε := by
  rw [GppTailEnergyExplicit.tail_eq hT]

end GppTailIff

#print axioms GppTailIff.tail_lt_iff
