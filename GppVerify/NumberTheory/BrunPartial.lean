/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Brun partial sum, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums over twin
pairs stated; values and control exact. Limit prose only.
-/

noncomputable section

namespace GppBrunPartial

theorem to_thirteen :
    (1 : ℝ) / 3 + 1 / 5 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 = 15676 / 15015 := by norm_num
theorem to_seven : (1 : ℝ) / 3 + 1 / 5 + 1 / 5 + 1 / 7 = 92 / 105 := by norm_num
theorem control_one : (15676 : ℝ) / 15015 ≠ 1 := by norm_num

end GppBrunPartial

end

#print axioms GppBrunPartial.to_thirteen
#print axioms GppBrunPartial.to_seven
#print axioms GppBrunPartial.control_one
