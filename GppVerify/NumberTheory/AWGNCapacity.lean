/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# AWGN capacity, finite exact cases

Langlands joint (Daniel, 2026-12-28). Capacity form stated via logarithm value;
zero, two and one cases exact. Information prose only.
-/

noncomputable section

namespace GppAWGNCapacity

def capacity (logValue : ℝ) : ℝ := logValue / 2

theorem zero : capacity 0 = 0 := by
  unfold capacity
  norm_num

theorem two : capacity 2 = 1 := by
  unfold capacity
  norm_num

theorem one : capacity 1 = 1 / 2 := by
  unfold capacity
  norm_num

end GppAWGNCapacity

end

#print axioms GppAWGNCapacity.zero
#print axioms GppAWGNCapacity.two
#print axioms GppAWGNCapacity.one
