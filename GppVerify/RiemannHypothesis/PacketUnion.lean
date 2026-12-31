/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WavePacketFinite
import Mathlib.Tactic

/-!
# Disjoint packet union

Literal scope: finite packets `S T : Finset ℝ`.
-/

open Finset

namespace GppPacketUnion

/-- Disjoint union adds energy. -/
theorem energy_union {S T : Finset ℝ} (h : Disjoint S T) :
    GppPrimePacket.energy (S ∪ T) =
      GppPrimePacket.energy S + GppPrimePacket.energy T := by
  unfold GppPrimePacket.energy
  exact sum_union h

/-- Subset packet has no more energy. -/
theorem energy_mono {S T : Finset ℝ} (h : S ⊆ T) :
    GppPrimePacket.energy S ≤ GppPrimePacket.energy T := by
  unfold GppPrimePacket.energy
  exact sum_le_sum_of_subset_of_nonneg h
    (fun _p _ _ => sq_nonneg _)

end GppPacketUnion

#print axioms GppPacketUnion.energy_union
#print axioms GppPacketUnion.energy_mono
