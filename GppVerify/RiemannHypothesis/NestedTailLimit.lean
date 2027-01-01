/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.TailIff
import GppVerify.RiemannHypothesis.NestedCauchyBalance
import Mathlib.Tactic

/-!
# Nested tail limit

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppNestedTailLimit

open GppArithmeticReflection GppWeilLadder

/-- Explicit small tails give limiting balance. -/
theorem exists_nonneg {S : ℕ → Finset ℝ} (f : ℝ → ℝ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (h : ∀ n, 0 ≤ GppHardyBalance.balance
      (GppPrimePacket.energy (S n))
      (poleTerm (autocorr f)) (primeSide (autocorr f))) :
    ∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L := by
  apply GppNestedCauchyBalance.exists_nonneg f hS _ h
  intro ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  exact ⟨N, fun m hm =>
    (GppTailIff.tail_lt_iff (hone m)).mp (hN m hm)⟩

end GppNestedTailLimit

#print axioms GppNestedTailLimit.exists_nonneg
