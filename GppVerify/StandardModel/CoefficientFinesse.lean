/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Coefficient finesse, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Coefficient form stated;
zero, half and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppCoefficientFinesse

def coeff (C R : ℝ) : ℝ := C * R / (1 - R) ^ 2

theorem zero (C : ℝ) : coeff C 0 = 0 := by
  unfold coeff
  ring

theorem half (C : ℝ) : coeff C (1 / 2) = 2 * C := by
  unfold coeff
  ring

theorem control : (1 : ℝ) - 1 = 0 := by ring

end GppCoefficientFinesse

end

#print axioms GppCoefficientFinesse.zero
#print axioms GppCoefficientFinesse.half
#print axioms GppCoefficientFinesse.control
