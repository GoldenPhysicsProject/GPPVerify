/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Hartley capacity, finite exact cases

Langlands joint (Daniel, 2026-12-28). Capacity form stated via logarithm value;
unit, doubling and zero cases exact. Information prose only.
-/

noncomputable section

namespace GppHartleyCapacity

def capacity (B logValue : ℝ) : ℝ := 2 * B * logValue

theorem unit : capacity 1 1 = 2 := by
  unfold capacity
  norm_num

theorem double_B (B logValue : ℝ) : capacity (2 * B) logValue = 2 * capacity B logValue := by
  unfold capacity
  ring

theorem zero (B : ℝ) : capacity B 0 = 0 := by
  unfold capacity
  ring

end GppHartleyCapacity

end

#print axioms GppHartleyCapacity.unit
#print axioms GppHartleyCapacity.double_B
#print axioms GppHartleyCapacity.zero
