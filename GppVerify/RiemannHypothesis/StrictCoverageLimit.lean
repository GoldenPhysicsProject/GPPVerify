/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceIff
import GppVerify.RiemannHypothesis.TailIff
import GppVerify.RiemannHypothesis.CauchyTail
import GppVerify.RiemannHypothesis.CauchyLimitDebt
import Mathlib.Tactic

/-!
# Strict coverage limit

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppStrictCoverageLimit

open Filter Topology
open GppArithmeticReflection GppWeilLadder

/-- Strict one packet coverage stays strict. -/
theorem exists_strict {S : ℕ → Finset ℝ} (f : ℝ → ℝ) (k : ℕ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (h : primeSide (autocorr f) <
      (∑ p ∈ S k, GppWavePacket.Ψ (S k) p ^ 2) +
        poleTerm (autocorr f)) :
    ∃ L, primeSide (autocorr f) <
      L + poleTerm (autocorr f) ∧ 0 ≤ L := by
  have hc : CauchySeq
      (fun n => GppPrimePacket.energy (S n)) := by
    apply GppCauchyTail.cauchy_of_tail hS
    intro ε hε
    obtain ⟨N, hN⟩ := htail ε hε
    exact ⟨N, fun m hm =>
      (GppTailIff.tail_lt_iff (hone m)).mp (hN m hm)⟩
  obtain ⟨L, hlim, -, hL0⟩ :=
    GppCauchyLimitDebt.exists_limit_debt 0 hc
  have hkL : GppPrimePacket.energy (S k) ≤ L := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop k] with n hn
    exact GppPacketUnion.energy_mono (hS k n hn)
  refine ⟨L, ?_, hL0⟩
  rw [GppWavePacket.norm_sq_eq_energy] at h
  linarith

end GppStrictCoverageLimit

#print axioms GppStrictCoverageLimit.exists_strict
