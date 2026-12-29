/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Malus law, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Intensity form stated;
aligned, crossed and half cases exact. Optics prose only.
-/

noncomputable section

namespace GppMalusLaw

def intensity (I0 c : ℝ) : ℝ := I0 * c ^ 2

theorem aligned (I0 : ℝ) : intensity I0 1 = I0 := by
  unfold intensity
  ring

theorem crossed (I0 : ℝ) : intensity I0 0 = 0 := by
  unfold intensity
  ring

theorem half (I0 : ℝ) : intensity I0 (1 / 2) = I0 / 4 := by
  unfold intensity
  ring

end GppMalusLaw

end

#print axioms GppMalusLaw.aligned
#print axioms GppMalusLaw.crossed
#print axioms GppMalusLaw.half
