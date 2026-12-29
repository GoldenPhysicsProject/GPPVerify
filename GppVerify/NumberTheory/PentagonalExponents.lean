/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Pentagonal exponents, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Generalized pentagonal
exponents stated; sums and control exact. Generating prose only.
-/

noncomputable section

namespace GppPentagonalExponents

theorem sum_five : (1 : ℝ) + 2 + 5 + 7 + 12 = 27 := by norm_num
theorem sum_four : (1 : ℝ) + 2 + 5 + 7 = 15 := by norm_num
theorem control_twentysix : (27 : ℝ) ≠ 26 := by norm_num

end GppPentagonalExponents

end

#print axioms GppPentagonalExponents.sum_five
#print axioms GppPentagonalExponents.sum_four
#print axioms GppPentagonalExponents.control_twentysix
