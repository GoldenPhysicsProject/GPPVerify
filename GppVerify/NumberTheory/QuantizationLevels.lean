/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Quantization levels, finite exact cases

Langlands joint (Daniel, 2026-12-28). Levels form stated;
one-bit, eight-bit and control cases exact. Information prose only.
-/

noncomputable section

namespace GppQuantizationLevels

def levels (b : ℕ) : ℕ := 2 ^ b

theorem one_bit : levels 1 = 2 := by
  unfold levels
  norm_num

theorem eight_bit : levels 8 = 256 := by
  unfold levels
  norm_num

theorem control : levels 8 ≠ 255 := by
  unfold levels
  norm_num

end GppQuantizationLevels

end

#print axioms GppQuantizationLevels.one_bit
#print axioms GppQuantizationLevels.eight_bit
#print axioms GppQuantizationLevels.control
