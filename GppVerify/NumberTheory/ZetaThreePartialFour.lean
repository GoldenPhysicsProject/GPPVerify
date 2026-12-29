/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Zeta-three partial sum to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Limit prose only.
-/

noncomputable section

namespace GppZetaThreePartialFour

theorem z_four : (1 : ℝ) + 1 / 8 + 1 / 27 + 1 / 64 = 2035 / 1728 := by norm_num
theorem z_two : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
theorem control_six_fifths : (2035 : ℝ) / 1728 ≠ 6 / 5 := by norm_num

end GppZetaThreePartialFour

end

#print axioms GppZetaThreePartialFour.z_four
#print axioms GppZetaThreePartialFour.z_two
#print axioms GppZetaThreePartialFour.control_six_fifths
