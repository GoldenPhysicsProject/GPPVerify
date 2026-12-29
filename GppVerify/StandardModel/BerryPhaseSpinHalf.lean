/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Berry phase for spin half, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `γ = -Ω/2` stated:
hemisphere, full sphere, opposite spin, zero control. Adiabatic
derivation prose only.
-/

noncomputable section

namespace GppBerry

def gamma (Ω : ℝ) : ℝ := -Ω / 2

theorem hemisphere : gamma (2 * Real.pi) = -Real.pi := by
  unfold gamma
  ring

theorem full_sphere : gamma (4 * Real.pi) = -2 * Real.pi := by
  unfold gamma
  ring

theorem opposite_spin (Ω : ℝ) : gamma (-Ω) = -gamma Ω := by
  unfold gamma
  ring

theorem control_zero : gamma 0 = 0 := by
  unfold gamma
  norm_num

end GppBerry

end

#print axioms GppBerry.hemisphere
#print axioms GppBerry.full_sphere
#print axioms GppBerry.opposite_spin
#print axioms GppBerry.control_zero
