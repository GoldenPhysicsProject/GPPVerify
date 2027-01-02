/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.OnePacketBalance
import GppVerify.RiemannHypothesis.ShiftedBalanceBreak
import Mathlib.Tactic

/-!
# Shifted one packet

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppShiftedOnePacket

open GppArithmeticReflection GppWeilLadder

/-- Limit holds, shifted packet breaks. -/
theorem exists_nonneg_and_shifted_negative
    {S : ℕ → Finset ℝ} (f : ℝ → ℝ) (k : ℕ) {c : ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (hW : 0 < GppPrimePacket.energy (S k))
    (hc : c ^ 2 < 1)
    (h0 : GppHardyBalance.balance
      (GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f)) = 0) :
    (∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L) ∧
    GppHardyBalance.balance
      (c ^ 2 * GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f)) < 0 :=
  ⟨GppOnePacketBalance.exists_nonneg f k hS hone htail
    (le_of_eq h0.symm),
   GppShiftedBalanceBreak.shifted_negative f hW hc h0⟩

end GppShiftedOnePacket

#print axioms
  GppShiftedOnePacket.exists_nonneg_and_shifted_negative
