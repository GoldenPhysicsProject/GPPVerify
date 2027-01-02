/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.OnePacketBalance
import GppVerify.RiemannHypothesis.FThetaBalanceBreak
import Mathlib.Tactic

/-!
# F theta one packet

Literal scope: nested packets above one, explicit `f`.
-/

namespace GppFThetaOnePacket

open GppArithmeticReflection GppWeilLadder

/-- Limit holds, F theta packet breaks. -/
theorem exists_nonneg_and_ftheta_negative
    {S : ℕ → Finset ℝ} (f : ℝ → ℝ) (k : ℕ) {θ : ℝ}
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (hone : ∀ n, ∀ p ∈ S n, 1 < p)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∑ p ∈ S m \ S N, (Real.log p) ^ 2 / p) < ε)
    (hθ : 0 < θ)
    (hW : 0 < GppPrimePacket.energy (S k))
    (h0 : GppHardyBalance.balance
      (GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f)) = 0) :
    (∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L) ∧
    GppHardyBalance.balance
      ((Real.exp (-θ)) ^ 2 *
        GppPrimePacket.energy (S k))
      (poleTerm (autocorr f)) (primeSide (autocorr f)) < 0 :=
  ⟨GppOnePacketBalance.exists_nonneg f k hS hone htail
    (le_of_eq h0.symm),
   GppFThetaBalanceBreak.ftheta_negative f hθ hW h0⟩

end GppFThetaOnePacket

#print axioms
  GppFThetaOnePacket.exists_nonneg_and_ftheta_negative
