/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Hook-length dimensions for S4, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Irrep dimensions stated;
square sum, hook quotient and control exact. Formula prose only.
-/

noncomputable section

namespace GppHookLengthS4

theorem square_sum : 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 = 24 := by norm_num
theorem hook_check : 24 / (4 * 2 * 1 * 1) = 3 := by norm_num
theorem control_omit : 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 ≠ 24 := by norm_num

end GppHookLengthS4

end

#print axioms GppHookLengthS4.square_sum
#print axioms GppHookLengthS4.hook_check
#print axioms GppHookLengthS4.control_omit
