/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Twin constant partial product, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Partial products over odd
primes stated; values and control exact. Limit prose only.
-/

noncomputable section

namespace GppTwinConstantPartial

theorem primes_357 : (3 : ℝ) / 4 * (15 / 16) * (35 / 36) = 175 / 256 := by norm_num
theorem primes_35 : (3 : ℝ) / 4 * (15 / 16) = 45 / 64 := by norm_num
theorem control_two_thirds : (175 : ℝ) / 256 ≠ 2 / 3 := by norm_num

end GppTwinConstantPartial

end

#print axioms GppTwinConstantPartial.primes_357
#print axioms GppTwinConstantPartial.primes_35
#print axioms GppTwinConstantPartial.control_two_thirds
