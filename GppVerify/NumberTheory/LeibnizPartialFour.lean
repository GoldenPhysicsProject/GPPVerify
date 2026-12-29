/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Leibniz partial sum to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Limit prose only.
-/

noncomputable section

namespace GppLeibnizPartialFour

theorem l_four : (1 : ℝ) - 1 / 3 + 1 / 5 - 1 / 7 = 76 / 105 := by norm_num
theorem l_two : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
theorem control_three_quarters : (76 : ℝ) / 105 ≠ 3 / 4 := by norm_num

end GppLeibnizPartialFour

end

#print axioms GppLeibnizPartialFour.l_four
#print axioms GppLeibnizPartialFour.l_two
#print axioms GppLeibnizPartialFour.control_three_quarters
