/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# BSC capacity, finite exact cases

Langlands joint (Daniel, 2026-12-28). Capacity form stated via entropy value;
zero, one and half cases exact. Information prose only.
-/

noncomputable section

namespace GppBSCCapacity

def capacity (h : ℝ) : ℝ := 1 - h

theorem zero : capacity 0 = 1 := by
  unfold capacity
  norm_num

theorem one : capacity 1 = 0 := by
  unfold capacity
  norm_num

theorem half : capacity (1 / 2) = 1 / 2 := by
  unfold capacity
  norm_num

end GppBSCCapacity

end

#print axioms GppBSCCapacity.zero
#print axioms GppBSCCapacity.one
#print axioms GppBSCCapacity.half
