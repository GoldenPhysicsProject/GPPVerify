/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Harmonic numbers to four, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial sums stated; values
and control exact. Series prose only.
-/

noncomputable section

namespace GppHarmonicFour

theorem h_four : (1 : ℝ) + 1 / 2 + 1 / 3 + 1 / 4 = 25 / 12 := by norm_num
theorem h_two : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
theorem control_two : (25 : ℝ) / 12 ≠ 2 := by norm_num

end GppHarmonicFour

end

#print axioms GppHarmonicFour.h_four
#print axioms GppHarmonicFour.h_two
#print axioms GppHarmonicFour.control_two
