/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Numerical aperture squared, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Squared form stated;
equal, example and swap cases exact. Optics prose only.
-/

noncomputable section

namespace GppNumericalAperture

def squared (n1 n2 : ℝ) : ℝ := n1 ^ 2 - n2 ^ 2

theorem equal (n : ℝ) : squared n n = 0 := by
  unfold squared
  ring

theorem example_case : squared 5 3 = 16 := by
  unfold squared
  norm_num

theorem swap (n1 n2 : ℝ) : squared n2 n1 = -squared n1 n2 := by
  unfold squared
  ring

end GppNumericalAperture

end

#print axioms GppNumericalAperture.equal
#print axioms GppNumericalAperture.example_case
#print axioms GppNumericalAperture.swap
