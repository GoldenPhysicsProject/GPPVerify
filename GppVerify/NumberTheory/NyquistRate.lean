/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Nyquist rate, finite exact cases

Langlands joint (Daniel, 2026-12-28). Rate form stated;
unit, doubling and zero cases exact. Information prose only.
-/

noncomputable section

namespace GppNyquistRate

def rate (B : ℝ) : ℝ := 2 * B

theorem unit : rate 1 = 2 := by
  unfold rate
  norm_num

theorem double_B (B : ℝ) : rate (2 * B) = 2 * rate B := by
  unfold rate
  ring

theorem zero : rate 0 = 0 := by
  unfold rate
  norm_num

end GppNyquistRate

end

#print axioms GppNyquistRate.unit
#print axioms GppNyquistRate.double_B
#print axioms GppNyquistRate.zero
