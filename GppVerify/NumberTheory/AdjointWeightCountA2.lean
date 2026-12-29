/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Adjoint weight count for A2, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Root and zero-weight counts
stated; total, split and control exact. Representation prose only.
-/

noncomputable section

namespace GppAdjointWeightsA2

theorem total : 6 + 2 = 8 := by norm_num
theorem root_split : 3 + 3 = 6 := by norm_num
theorem rank : (2 : ℕ) = 2 := by norm_num
theorem control_zero_one : 6 + 1 ≠ 8 := by norm_num

end GppAdjointWeightsA2

end

#print axioms GppAdjointWeightsA2.total
#print axioms GppAdjointWeightsA2.root_split
#print axioms GppAdjointWeightsA2.rank
#print axioms GppAdjointWeightsA2.control_zero_one
