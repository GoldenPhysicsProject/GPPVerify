/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Singleton bound, finite exact cases

Langlands joint (Daniel, 2026-12-28). Bound form stated;
example, equal and control cases exact. Code prose only.
-/

noncomputable section

namespace GppSingletonBound

def bound (n k : ℝ) : ℝ := n - k + 1

theorem example_case : bound 255 223 = 33 := by
  unfold bound
  norm_num

theorem equal (n : ℝ) : bound n n = 1 := by
  unfold bound
  ring

theorem control : bound 255 223 ≠ 34 := by
  unfold bound
  norm_num

end GppSingletonBound

end

#print axioms GppSingletonBound.example_case
#print axioms GppSingletonBound.equal
#print axioms GppSingletonBound.control
