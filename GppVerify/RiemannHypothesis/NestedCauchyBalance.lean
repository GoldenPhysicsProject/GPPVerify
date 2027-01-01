/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CauchyTail
import GppVerify.RiemannHypothesis.ActualBalanceLimit
import Mathlib.Tactic

/-!
# Nested Cauchy balance

Literal scope: nested packets, small tails, explicit `f`.
-/

namespace GppNestedCauchyBalance

open GppArithmeticReflection GppWeilLadder

/-- Small tails give nonnegative limiting balance. -/
theorem exists_nonneg {S : ℕ → Finset ℝ} (f : ℝ → ℝ)
    (hS : ∀ m n, m ≤ n → S m ⊆ S n)
    (htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      GppPrimePacket.energy (S m \ S N) < ε)
    (h : ∀ n, 0 ≤ GppHardyBalance.balance
      (GppPrimePacket.energy (S n))
      (poleTerm (autocorr f)) (primeSide (autocorr f))) :
    ∃ L, 0 ≤ GppHardyBalance.balance L
      (poleTerm (autocorr f)) (primeSide (autocorr f)) ∧
      0 ≤ L :=
  GppActualBalanceLimit.exists_actual_balance_nonneg f
    (GppCauchyTail.cauchy_of_tail hS htail) h

end GppNestedCauchyBalance

#print axioms GppNestedCauchyBalance.exists_nonneg
