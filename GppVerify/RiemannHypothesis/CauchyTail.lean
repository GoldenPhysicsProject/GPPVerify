/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.EnergyTail
import GppVerify.RiemannHypothesis.PacketLimit
import Mathlib.Tactic

/-!
# Cauchy tail

Literal scope: nested packets, tail energy small.
-/

open Filter Topology

namespace GppCauchyTail

/-- Small tails give Cauchy energies. -/
theorem cauchy_of_tail {S : ℕ → Finset ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      GppPrimePacket.energy (S m \ S N) < ε) :
    CauchySeq (fun n => GppPrimePacket.energy (S n)) := by
  rw [Metric.cauchySeq_iff'] 
  intro ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  refine ⟨N, fun m hm => ?_⟩
  have hgain := GppEnergyTail.tail_eq_gain (hS N m hm)
  have hmono := GppPacketUnion.energy_mono (hS N m hm)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have := hN m hm
  linarith

/-- Cauchy energies have small gains. -/
theorem gain_small_of_cauchy {S : ℕ → Finset ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hc : CauchySeq (fun n => GppPrimePacket.energy (S n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N,
      GppPrimePacket.energy (S m \ S N) < ε := by
  rw [Metric.cauchySeq_iff']  at hc
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun m hm => ?_⟩
  have hgain := GppEnergyTail.tail_eq_gain (hS N m hm)
  have hmono := GppPacketUnion.energy_mono (hS N m hm)
  have hd := hN m hm
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hd
  linarith

end GppCauchyTail

#print axioms GppCauchyTail.cauchy_of_tail
#print axioms GppCauchyTail.gain_small_of_cauchy
