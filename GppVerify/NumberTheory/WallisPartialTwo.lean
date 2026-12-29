/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Wallis partial product to two, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial products stated;
values and control exact. Limit prose only.
-/

noncomputable section

namespace GppWallisPartialTwo

theorem w_two : ((2 : ℝ) / 1 * (2 / 3)) * (4 / 3 * (4 / 5)) = 64 / 45 := by norm_num
theorem w_one : (2 : ℝ) / 1 * (2 / 3) = 4 / 3 := by norm_num
theorem control_three_halves : (64 : ℝ) / 45 ≠ 3 / 2 := by norm_num

end GppWallisPartialTwo

end

#print axioms GppWallisPartialTwo.w_two
#print axioms GppWallisPartialTwo.w_one
#print axioms GppWallisPartialTwo.control_three_halves
