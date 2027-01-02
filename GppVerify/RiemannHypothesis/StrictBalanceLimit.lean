/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceIff
import GppVerify.RiemannHypothesis.StrictCoverageLimit
import Mathlib.Tactic

/-!
# Strict balance limit

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppStrictBalanceLimit

open GppArithmeticReflection GppWeilLadder

/-- Strict balance stays strict. -/
theorem exists_pos {S : ℕ → Finset ℝ} (f : ℝ → ℝ) (k : ℕ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (h : 0 < GppHardyBalance.balance
      (GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f))) :
    ∃ L, 0 < GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L := by
  have hcov : primeSide (autocorr f) <
      (∑ p ∈ S k, GppWavePacket.Ψ (S k) p ^ 2) +
        poleTerm (autocorr f) := by
    rw [GppBoundaryFluxDictionary.balance_eq] at h
    linarith
  obtain ⟨L, hL, hL0⟩ :=
    GppStrictCoverageLimit.exists_strict f k hS hone htail hcov
  exact ⟨L, by
    unfold GppHardyBalance.balance; linarith, hL0⟩

end GppStrictBalanceLimit

#print axioms GppStrictBalanceLimit.exists_pos
