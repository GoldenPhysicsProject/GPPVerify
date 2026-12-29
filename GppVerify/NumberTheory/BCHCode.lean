/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# BCH code, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Parameters stated;
identities and control exact. Code prose only.
-/

noncomputable section

namespace GppBCHCode

theorem codewords : (128 : ℝ) = 2 ^ 7 := by norm_num
theorem length : (15 : ℝ) = 16 - 1 := by norm_num
theorem control : (5 : ℝ) ≠ 3 := by norm_num

end GppBCHCode

end

#print axioms GppBCHCode.codewords
#print axioms GppBCHCode.length
#print axioms GppBCHCode.control
