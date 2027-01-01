/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceIff
import GppVerify.RiemannHypothesis.NestedTailLimit
import Mathlib.Tactic

/-!
# Covered limit

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppCoveredLimit

open GppArithmeticReflection GppWeilLadder

/-- Termwise coverage gives limiting coverage. -/
theorem exists_covered {S : ℕ → Finset ℝ} (f : ℝ → ℝ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (h : ∀ n, primeSide (autocorr f) ≤
      (∑ p ∈ S n, GppWavePacket.Ψ (S n) p ^ 2) +
        poleTerm (autocorr f)) :
    ∃ L, primeSide (autocorr f) ≤
      L + poleTerm (autocorr f) ∧ 0 ≤ L := by
  obtain ⟨L, hL, hL0⟩ :=
    GppNestedTailLimit.exists_nonneg f hS hone htail
      (fun n => (GppBalanceIff.balance_nonneg_iff
        (S n) f).mpr (h n))
  exact ⟨L, by
    unfold GppHardyBalance.balance at hL; linarith, hL0⟩

end GppCoveredLimit

#print axioms GppCoveredLimit.exists_covered
