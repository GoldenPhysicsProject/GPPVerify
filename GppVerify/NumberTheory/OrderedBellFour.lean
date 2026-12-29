/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Ordered Bell number for four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Value stated; weighted sum,
binomial check and control exact. Enumeration prose only.
-/

noncomputable section

namespace GppOrderedBellFour

theorem weighted_sum : 1 + 14 + 36 + 24 = 75 := by norm_num
theorem binomial_check : 1 + 4 * 3 + 6 * 3 + 4 * 13 = 75 := by norm_num
theorem control_bell : 75 ≠ 15 := by norm_num

end GppOrderedBellFour

end

#print axioms GppOrderedBellFour.weighted_sum
#print axioms GppOrderedBellFour.binomial_check
#print axioms GppOrderedBellFour.control_bell
