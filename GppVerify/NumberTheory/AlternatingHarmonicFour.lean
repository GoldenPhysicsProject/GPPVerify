/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Alternating harmonic to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Series prose only.
-/

noncomputable section

namespace GppAltHarmonicFour

theorem a_four : (1 : ℝ) - 1 / 2 + 1 / 3 - 1 / 4 = 7 / 12 := by norm_num
theorem a_two : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
theorem control_one : (7 : ℝ) / 12 ≠ 1 := by norm_num

end GppAltHarmonicFour

end

#print axioms GppAltHarmonicFour.a_four
#print axioms GppAltHarmonicFour.a_two
#print axioms GppAltHarmonicFour.control_one
