/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Catalan beta partial sum to five, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Limit prose only.
-/

noncomputable section

namespace GppCatalanBetaPartialFive

theorem beta_five : (1 : ℝ) - 1 / 9 + 1 / 25 - 1 / 49 + 1 / 81 = 91369 / 99225 := by norm_num
theorem beta_three : (1 : ℝ) - 1 / 9 + 1 / 25 = 209 / 225 := by norm_num
theorem control_one : (91369 : ℝ) / 99225 ≠ 1 := by norm_num

end GppCatalanBetaPartialFive

end

#print axioms GppCatalanBetaPartialFive.beta_five
#print axioms GppCatalanBetaPartialFive.beta_three
#print axioms GppCatalanBetaPartialFive.control_one
