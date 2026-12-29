/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Waldspurger square, finite hypothesis form

Langlands joint (Daniel, 2026-12-28). Central-value hypothesis
`L = C |P|²` stated: nonnegativity, vanishing iff period vanishes,
scaling, sign control. Period existence prose only.
-/

noncomputable section

namespace GppWaldspurger

theorem nonneg {C P : ℝ} (hC : 0 ≤ C) :
    0 ≤ C * P ^ 2 := by positivity

theorem eq_zero_iff {C P : ℝ} (hC : 0 < C) :
    C * P ^ 2 = 0 ↔ P = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h
  · intro h
    rw [h]
    simp

theorem scaling (C P : ℝ) :
    C * (2 * P) ^ 2 = 4 * (C * P ^ 2) := by ring

theorem control_sign {C P : ℝ} (hC : C < 0) (hP : P ≠ 0) :
    C * P ^ 2 < 0 := by
  apply mul_neg_of_neg_of_pos hC
  positivity

end GppWaldspurger

end

#print axioms GppWaldspurger.nonneg
#print axioms GppWaldspurger.eq_zero_iff
#print axioms GppWaldspurger.scaling
#print axioms GppWaldspurger.control_sign
