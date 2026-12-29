/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Basel partial sum to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Limit prose only.
-/

noncomputable section

namespace GppBaselPartialFour

theorem b_four : (1 : ℝ) + 1 / 4 + 1 / 9 + 1 / 16 = 205 / 144 := by norm_num
theorem b_two : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
theorem control_three_half : (205 : ℝ) / 144 ≠ 3 / 2 := by norm_num

end GppBaselPartialFour

end

#print axioms GppBaselPartialFour.b_four
#print axioms GppBaselPartialFour.b_two
#print axioms GppBaselPartialFour.control_three_half
