/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Friis noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Cascade form stated;
ideal, unit gain and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppFriisNoise

def total (f1 f2 g1 : ℝ) : ℝ := f1 + (f2 - 1) / g1

theorem ideal (f1 g1 : ℝ) : total f1 1 g1 = f1 := by
  unfold total
  ring

theorem unit_gain (f1 f2 : ℝ) : total f1 f2 1 = f1 + f2 - 1 := by
  unfold total
  ring

theorem control : total 1 2 1 = 2 := by
  unfold total
  ring

end GppFriisNoise

end

#print axioms GppFriisNoise.ideal
#print axioms GppFriisNoise.unit_gain
#print axioms GppFriisNoise.control
