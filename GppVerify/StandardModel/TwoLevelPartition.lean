/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Two-level partition function, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Partition form stated;
two values and probability sum exact. Statistical prose only.
-/

noncomputable section

namespace GppTwoLevelPartition

def partFn (e : ℝ) : ℝ := 1 + e

theorem e_one : partFn 1 = 2 := by
  unfold partFn
  norm_num

theorem e_half : partFn (1 / 2) = 3 / 2 := by
  unfold partFn
  norm_num

theorem prob_sum (e : ℝ) (h : partFn e ≠ 0) :
    1 / partFn e + e / partFn e = 1 := by
  unfold partFn at *
  field_simp
  ring

end GppTwoLevelPartition

end

#print axioms GppTwoLevelPartition.e_one
#print axioms GppTwoLevelPartition.e_half
#print axioms GppTwoLevelPartition.prob_sum
