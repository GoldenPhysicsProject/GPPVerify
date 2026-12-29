/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Artin constant partial product, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial products over the
first primes stated; values and control exact. Limit prose only.
-/

noncomputable section

namespace GppArtinConstantPartial

theorem primes_235 : (1 : ℝ) / 2 * (5 / 6) * (19 / 20) = 19 / 48 := by norm_num
theorem primes_23 : (1 : ℝ) / 2 * (5 / 6) = 5 / 12 := by norm_num
theorem control_three_eighths : (19 : ℝ) / 48 ≠ 3 / 8 := by norm_num

end GppArtinConstantPartial

end

#print axioms GppArtinConstantPartial.primes_235
#print axioms GppArtinConstantPartial.primes_23
#print axioms GppArtinConstantPartial.control_three_eighths
