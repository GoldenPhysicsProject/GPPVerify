/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Unsigned Stirling first kind for four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Row values stated; sum,
recurrence check and control exact. Cycle prose only.
-/

noncomputable section

namespace GppStirlingFirstFour

theorem row_sum : 6 + 11 + 6 + 1 = 24 := by norm_num
theorem recurrence_check : 2 + 3 * 3 = 11 := by norm_num
theorem control_omit : 6 + 6 + 1 ≠ 24 := by norm_num

end GppStirlingFirstFour

end

#print axioms GppStirlingFirstFour.row_sum
#print axioms GppStirlingFirstFour.recurrence_check
#print axioms GppStirlingFirstFour.control_omit
