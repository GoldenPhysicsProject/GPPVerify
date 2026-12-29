/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Large Schroder numbers, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Initial values stated;
recurrence check, sum and control exact. Path prose only.
-/

noncomputable section

namespace GppSchroder

theorem recurrence_check : 6 + 2 * (6 + 2) = 22 := by norm_num
theorem sum_first_four : 1 + 2 + 6 + 22 = 31 := by norm_num
theorem control_catalan : 14 ≠ 22 := by norm_num

end GppSchroder

end

#print axioms GppSchroder.recurrence_check
#print axioms GppSchroder.sum_first_four
#print axioms GppSchroder.control_catalan
