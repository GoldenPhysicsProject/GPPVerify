/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# BEC capacity, finite exact cases

Langlands joint (Daniel, 2026-12-28). Capacity form stated;
zero, one and quarter cases exact. Information prose only.
-/

noncomputable section

namespace GppBECCapacity

def capacity (e : ℝ) : ℝ := 1 - e

theorem zero : capacity 0 = 1 := by
  unfold capacity
  norm_num

theorem one : capacity 1 = 0 := by
  unfold capacity
  norm_num

theorem quarter : capacity (1 / 4) = 3 / 4 := by
  unfold capacity
  norm_num

end GppBECCapacity

end

#print axioms GppBECCapacity.zero
#print axioms GppBECCapacity.one
#print axioms GppBECCapacity.quarter
