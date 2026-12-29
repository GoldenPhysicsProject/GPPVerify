/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Hamming code, finite arithmetic

Langlands joint (Daniel, 2026-12-28). Parameters stated;
identities and control exact. Code prose only.
-/

noncomputable section

namespace GppHammingCode

theorem codewords : (16 : ℝ) = 2 ^ 4 := by norm_num
theorem length : (7 : ℝ) = 4 + 3 := by norm_num
theorem control : (3 : ℝ) ≠ 4 := by norm_num

end GppHammingCode

end

#print axioms GppHammingCode.codewords
#print axioms GppHammingCode.length
#print axioms GppHammingCode.control
