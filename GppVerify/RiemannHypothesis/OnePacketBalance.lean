/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceIff
import GppVerify.RiemannHypothesis.OnePacketLimit
import Mathlib.Tactic

/-!
# One packet balance

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppOnePacketBalance

open GppArithmeticReflection GppWeilLadder

/-- One packet balance gives limiting balance. -/
theorem exists_nonneg {S : ℕ → Finset ℝ} (f : ℝ → ℝ) (k : ℕ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (h : 0 ≤ GppHardyBalance.balance
      (GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f))) :
    ∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L := by
  obtain ⟨L, hL, hL0⟩ :=
    GppOnePacketLimit.exists_covered f k hS hone htail
      ((GppBalanceIff.balance_nonneg_iff (S k) f).mp h)
  exact ⟨L, by
    unfold GppHardyBalance.balance; linarith, hL0⟩

end GppOnePacketBalance

#print axioms GppOnePacketBalance.exists_nonneg
