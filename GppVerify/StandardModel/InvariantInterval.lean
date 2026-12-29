/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Invariant interval, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Interval form stated;
lightlike, timelike and spacelike cases exact. Metric prose only.
-/

noncomputable section

namespace GppInvariantInterval

def intervalSq (c t x : ℝ) : ℝ := c ^ 2 * t ^ 2 - x ^ 2

theorem lightlike (c t : ℝ) : intervalSq c t (c * t) = 0 := by
  unfold intervalSq
  ring

theorem timelike (c t : ℝ) : intervalSq c t 0 = c ^ 2 * t ^ 2 := by
  unfold intervalSq
  ring

theorem spacelike (c x : ℝ) : intervalSq c 0 x = -x ^ 2 := by
  unfold intervalSq
  ring

end GppInvariantInterval

end

#print axioms GppInvariantInterval.lightlike
#print axioms GppInvariantInterval.timelike
#print axioms GppInvariantInterval.spacelike
