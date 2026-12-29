/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Stirling numbers for four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Stirling values stated;
Bell sum, recurrence check and control exact. Partition prose only.
-/

noncomputable section

namespace GppStirlingBellFour

theorem bell_sum : 1 + 7 + 6 + 1 = 15 := by norm_num
theorem recurrence_check : 2 * 3 + 1 = 7 := by norm_num
theorem control_omit : 1 + 6 + 1 ≠ 15 := by norm_num

end GppStirlingBellFour

end

#print axioms GppStirlingBellFour.bell_sum
#print axioms GppStirlingBellFour.recurrence_check
#print axioms GppStirlingBellFour.control_omit
