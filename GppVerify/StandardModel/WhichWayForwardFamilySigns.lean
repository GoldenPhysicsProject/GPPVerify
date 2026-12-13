/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.StandardModel.WhichWayForwardArithmetic
import Mathlib.Tactic

/-!
# Which Way Is Forward: family signs

The per-family sign pattern of `X = 3(B-L)`: within one generation the
quark families and lepton families carry opposite X signs in LH Weyl
convention, every family is odd, and three identical generations preserve
the anomaly cancellation of `WhichWayForwardArithmetic`.
-/

namespace GppWWIFFamilySigns

open GppWWIFArithmetic

/-- Quark-family charges (Q, u^c, d^c) and lepton-family charges
(L, e^c, N^c): each family total cancels separately. -/
theorem family_signs_opposite :
    (6 : ℤ) * 1 + 3 * (-1) + 3 * (-1) = 0 ∧
    (2 : ℤ) * (-3) + 1 * 3 + 1 * 3 = 0 := by norm_num

/-- Three generations: anomaly sums still cancel. -/
theorem three_generations_cancel :
    3 * (generation.map fun p => (p.1 : ℤ) * p.2).sum = 0 ∧
    3 * (generation.map fun p => (p.1 : ℤ) * p.2 ^ 3).sum = 0 := by
  rw [linear_anomaly_cancels, cubic_anomaly_cancels]
  norm_num

/-- Every family's deck parity is -1: odd charge in every family. -/
theorem family_deck_parity :
    ∀ p ∈ generation, Odd p.2 := by decide

end GppWWIFFamilySigns

#print axioms GppWWIFFamilySigns.family_signs_opposite
#print axioms GppWWIFFamilySigns.three_generations_cancel
#print axioms GppWWIFFamilySigns.family_deck_parity
