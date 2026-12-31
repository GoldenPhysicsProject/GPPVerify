/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PacketUnion
import Mathlib.Tactic

/-!
# Energy tail

Literal scope: packets `S ⊆ T`, tail `T \ S`.
-/

open Finset

namespace GppEnergyTail

/-- Tail energy is the gain. -/
theorem energy_tail {S T : Finset ℝ} (h : S ⊆ T) :
    GppPrimePacket.energy T =
      GppPrimePacket.energy S +
        GppPrimePacket.energy (T \ S) := by
  conv_lhs => rw [← union_sdiff_cancel h]
  exact GppPacketUnion.energy_union
    (disjoint_sdiff_right.mono_left (subset_union_left))

theorem tail_eq_gain {S T : Finset ℝ} (h : S ⊆ T) :
    GppPrimePacket.energy (T \ S) =
      GppPrimePacket.energy T - GppPrimePacket.energy S := by
  have := energy_tail h
  linarith

/-- Small tail exactly when gain small. -/
theorem tail_lt_iff {S T : Finset ℝ} (h : S ⊆ T) (ε : ℝ) :
    GppPrimePacket.energy (T \ S) < ε ↔
      GppPrimePacket.energy T - GppPrimePacket.energy S < ε := by
  rw [tail_eq_gain h]

end GppEnergyTail

#print axioms GppEnergyTail.energy_tail
#print axioms GppEnergyTail.tail_lt_iff
