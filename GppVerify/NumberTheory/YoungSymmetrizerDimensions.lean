/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Young symmetrizer dimensions, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Irrep dimensions stated;
square sum, tensor dimension and control exact. Schur-Weyl prose
only.
-/

noncomputable section

namespace GppYoungDimensions

theorem square_sum : 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 6 := by norm_num
theorem tensor_dim : 2 * 2 = 1 + 1 + 2 := by norm_num
theorem control_omit_sign : 1 ^ 2 + 2 ^ 2 ≠ 6 := by norm_num

end GppYoungDimensions

end

#print axioms GppYoungDimensions.square_sum
#print axioms GppYoungDimensions.tensor_dim
#print axioms GppYoungDimensions.control_omit_sign
