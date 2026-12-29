/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Code rate, finite exact cases

Langlands joint (Daniel, 2026-12-28). Rate form stated;
example, half and control cases exact. Code prose only.
-/

noncomputable section

namespace GppCodeRate

def rate (n k : ℝ) : ℝ := k / n

theorem hamming : rate 7 4 = 4 / 7 := by
  unfold rate
  norm_num

theorem golay : rate 24 12 = 1 / 2 := by
  unfold rate
  norm_num

theorem control : rate 7 4 ≠ 1 / 2 := by
  unfold rate
  norm_num

end GppCodeRate

end

#print axioms GppCodeRate.hamming
#print axioms GppCodeRate.golay
#print axioms GppCodeRate.control
