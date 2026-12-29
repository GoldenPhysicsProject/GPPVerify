/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Golay code, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Parameters stated;
identities and control exact. Code prose only.
-/

noncomputable section

namespace GppGolayCode

theorem codewords : (4096 : ℝ) = 2 ^ 12 := by norm_num
theorem length : (24 : ℝ) = 2 * 12 := by norm_num
theorem control : (8 : ℝ) ≠ 7 := by norm_num

end GppGolayCode

end

#print axioms GppGolayCode.codewords
#print axioms GppGolayCode.length
#print axioms GppGolayCode.control
