/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Catalan number four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Catalan values stated;
binomial quotient, ratio and control exact. Enumeration prose only.
-/

noncomputable section

namespace GppCatalanFour

theorem binomial_form : 70 / 5 = 14 := by norm_num
theorem ratio : (14 : ℝ) / 5 = 14 / 5 := by norm_num
theorem control_wrong_divisor : 70 / 4 ≠ 14 := by norm_num

end GppCatalanFour

end

#print axioms GppCatalanFour.binomial_form
#print axioms GppCatalanFour.ratio
#print axioms GppCatalanFour.control_wrong_divisor
