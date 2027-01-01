/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.EnergyTail
import Mathlib.Tactic

/-!
# Tail energy explicit

Literal scope: finite packets above one.
-/

namespace GppTailEnergyExplicit

/-- Tail energy is explicit prime sum. -/
theorem tail_eq {S T : Finset ℝ}
    (hT : ∀ p ∈ T, 1 < p) :
    GppPrimePacket.energy (T \ S) =
      ∑ p ∈ T \ S, (Real.log p) ^ 2 / p :=
  GppPrimePacket.energy_eq _ (fun p hp =>
    hT p (Finset.mem_sdiff.mp hp).1)

end GppTailEnergyExplicit

#print axioms GppTailEnergyExplicit.tail_eq
