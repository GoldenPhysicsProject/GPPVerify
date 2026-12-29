/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Reed-Solomon code, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Parameters stated;
identities and control exact. Code prose only.
-/

noncomputable section

namespace GppReedSolomonCode

theorem distance : (255 : ℝ) - 223 + 1 = 33 := by norm_num
theorem length : (255 : ℝ) = 256 - 1 := by norm_num
theorem control : (33 : ℝ) ≠ 32 := by norm_num

end GppReedSolomonCode

end

#print axioms GppReedSolomonCode.distance
#print axioms GppReedSolomonCode.length
#print axioms GppReedSolomonCode.control
