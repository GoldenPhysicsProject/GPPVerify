/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.QuotientFinite
import Mathlib.Tactic

/-!
# Determinant, finite layer

`s = Δ` regardless; mechanism layer. Doubled operator,
pair across shadow, determinant over pair. Finite form:
pair determinant `x * y - 1`, shadow swap invariant,
equator value `x² - 1`, zero exactly at unit modulus.
-/

noncomputable section

namespace GppDeterminantFinite

/-- Pair determinant across shadow. -/
def pairDet (x y : ℝ) : ℝ :=
  x * y - 1

theorem pairDet_swap (x y : ℝ) :
    pairDet y x = pairDet x y := by
  unfold pairDet
  ring

theorem pairDet_self (x : ℝ) :
    pairDet x x = x ^ 2 - 1 := by
  unfold pairDet
  ring

theorem pairDet_eq_zero_iff (x y : ℝ) :
    pairDet x y = 0 ↔ x * y = 1 := by
  unfold pairDet
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

end GppDeterminantFinite

end

#print axioms GppDeterminantFinite.pairDet_swap
