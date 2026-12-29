/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Average code length, finite exact cases

Langlands joint (Daniel, 2026-12-28). Average values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppAverageCodeLength

theorem case11 : (1 : ℝ) / 2 * 1 + 1 / 2 * 1 = 1 := by ring

theorem case122 : (1 : ℝ) / 2 * 1 + 1 / 4 * 2 + 1 / 4 * 2 = 3 / 2 := by ring

theorem control : (1 : ℝ) / 2 * 2 + 1 / 2 * 2 = 2 := by ring

end GppAverageCodeLength

end

#print axioms GppAverageCodeLength.case11
#print axioms GppAverageCodeLength.case122
#print axioms GppAverageCodeLength.control
