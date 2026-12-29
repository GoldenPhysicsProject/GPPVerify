/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Coxeter data for A2, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Exponents and Coxeter number
stated; sums, degrees and control exact. Coxeter prose only.
-/

noncomputable section

namespace GppCoxeterA2

theorem exponent_sum : 1 + 2 = 3 := by norm_num
theorem degree_product : (1 + 1) * (2 + 1) = 6 := by norm_num
theorem degrees : (1 + 1, 2 + 1) = (2, 3) := by norm_num
theorem control_h2 : (1 + 1) * (1 + 1) ≠ 6 := by norm_num

end GppCoxeterA2

end

#print axioms GppCoxeterA2.exponent_sum
#print axioms GppCoxeterA2.degree_product
#print axioms GppCoxeterA2.degrees
#print axioms GppCoxeterA2.control_h2
