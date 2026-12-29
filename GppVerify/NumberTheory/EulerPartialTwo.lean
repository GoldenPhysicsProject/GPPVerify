/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Euler partial product at s = 2, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial products over the
first primes stated; values and control exact. Limit prose only.
-/

noncomputable section

namespace GppEulerPartialTwo

theorem primes_235 : (4 : ℝ) / 3 * (9 / 8) * (25 / 24) = 25 / 16 := by norm_num
theorem primes_23 : (4 : ℝ) / 3 * (9 / 8) = 3 / 2 := by norm_num
theorem control_eight_fifths : (25 : ℝ) / 16 ≠ 8 / 5 := by norm_num

end GppEulerPartialTwo

end

#print axioms GppEulerPartialTwo.primes_235
#print axioms GppEulerPartialTwo.primes_23
#print axioms GppEulerPartialTwo.control_eight_fifths
