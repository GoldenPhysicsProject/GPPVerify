/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PacketUnion
import Mathlib.Tactic

/-!
# Nested packet limit

Literal scope: nested packets `S : ℕ → Finset ℝ`, bounded
energy.
-/

open Filter Topology

namespace GppPacketLimit

/-- Nested packet energies are monotone. -/
theorem energy_monotone {S : ℕ → Finset ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n) :
    Monotone (fun n => GppPrimePacket.energy (S n)) :=
  fun m n hmn => GppPacketUnion.energy_mono (hS m n hmn)

/-- Bounded nested packet energy converges. -/
theorem energy_tendsto {S : ℕ → Finset ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hbdd : BddAbove (Set.range
      (fun n => GppPrimePacket.energy (S n)))) :
    Tendsto (fun n => GppPrimePacket.energy (S n)) atTop
      (nhds (⨆ n, GppPrimePacket.energy (S n))) :=
  tendsto_atTop_ciSup (energy_monotone hS) hbdd

end GppPacketLimit

#print axioms GppPacketLimit.energy_monotone
#print axioms GppPacketLimit.energy_tendsto
