/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Motzkin numbers, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Initial values stated; next
value check, sum and control exact. Path prose only.
-/

noncomputable section

namespace GppMotzkin

theorem next_check : 9 + 2 * 4 + 4 = 21 := by norm_num
theorem sum_first_five : 1 + 1 + 2 + 4 + 9 = 17 := by norm_num
theorem control_catalan : 14 ≠ 9 := by norm_num

end GppMotzkin

end

#print axioms GppMotzkin.next_check
#print axioms GppMotzkin.sum_first_five
#print axioms GppMotzkin.control_catalan
