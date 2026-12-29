/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# SU(3) tensor dimensions, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Decomposition dimensions
stated; dimension sums, triality sums and control exact.
Decomposition prose only.
-/

noncomputable section

namespace GppSU3Tensor

theorem fund_antifund : 3 * 3 = 8 + 1 := by norm_num
theorem fund_fund : 3 * 3 = 6 + 3 := by norm_num
theorem triality_cancel : (1 + 2 : ℤ) % 3 = 0 := by norm_num
theorem triality_double : (1 + 1 : ℤ) % 3 = 2 := by norm_num
theorem control_adjoint_alone : 8 ≠ 3 * 3 := by norm_num

end GppSU3Tensor

end

#print axioms GppSU3Tensor.fund_antifund
#print axioms GppSU3Tensor.fund_fund
#print axioms GppSU3Tensor.triality_cancel
#print axioms GppSU3Tensor.triality_double
#print axioms GppSU3Tensor.control_adjoint_alone
