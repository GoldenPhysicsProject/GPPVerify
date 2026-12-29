/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Range coding, finite exact cases

Langlands joint (Daniel, 2026-12-28). Range form stated;
unit, half and control cases exact. Information prose only.
-/

noncomputable section

namespace GppRangeCoding

def rangeWidth (high low : ℝ) : ℝ := high - low

theorem unit (low : ℝ) : rangeWidth (low + 1) low = 1 := by
  unfold rangeWidth
  ring

theorem half (low : ℝ) : rangeWidth (low + 1 / 2) low = 1 / 2 := by
  unfold rangeWidth
  ring

theorem control (x : ℝ) : rangeWidth x x = 0 := by
  unfold rangeWidth
  ring

end GppRangeCoding

end

#print axioms GppRangeCoding.unit
#print axioms GppRangeCoding.half
#print axioms GppRangeCoding.control
