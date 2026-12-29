/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Wall plug efficiency, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Product form stated;
unit, half and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppWallPlugEfficiency

def total (a b : ℝ) : ℝ := a * b

theorem unit : total 1 1 = 1 := by
  unfold total
  ring

theorem half : total (1 / 2) (1 / 2) = 1 / 4 := by
  unfold total
  ring

theorem control (x : ℝ) : total 0 x = 0 := by
  unfold total
  ring

end GppWallPlugEfficiency

end

#print axioms GppWallPlugEfficiency.unit
#print axioms GppWallPlugEfficiency.half
#print axioms GppWallPlugEfficiency.control
