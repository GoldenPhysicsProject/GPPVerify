/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# McKay-Thompson 2A, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Coefficients stated;
factorizations and control exact. Modular prose only.
-/

noncomputable section

namespace GppMcKayThompson2A

theorem coeff_one : (4372 : ℝ) = 4 * 1093 := by norm_num
theorem coeff_two : (96256 : ℝ) = 2 * 48128 := by norm_num
theorem control : (4372 : ℝ) ≠ 4371 := by norm_num

end GppMcKayThompson2A

end

#print axioms GppMcKayThompson2A.coeff_one
#print axioms GppMcKayThompson2A.coeff_two
#print axioms GppMcKayThompson2A.control
