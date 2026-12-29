/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Mertens product partial, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial products over the
first primes stated; values and control exact. Limit prose only.
-/

noncomputable section

namespace GppMertensProductPartial

theorem primes_235 : (1 : ℝ) / 2 * (2 / 3) * (4 / 5) = 4 / 15 := by norm_num
theorem primes_23 : (1 : ℝ) / 2 * (2 / 3) = 1 / 3 := by norm_num
theorem control_one_quarter : (4 : ℝ) / 15 ≠ 1 / 4 := by norm_num

end GppMertensProductPartial

end

#print axioms GppMertensProductPartial.primes_235
#print axioms GppMertensProductPartial.primes_23
#print axioms GppMertensProductPartial.control_one_quarter
