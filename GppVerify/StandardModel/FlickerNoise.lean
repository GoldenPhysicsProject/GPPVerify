/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Flicker noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Spectrum form stated;
unit, half and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppFlickerNoise

def spectrum (C f : ℝ) : ℝ := C / f

theorem unit (C : ℝ) (h : C ≠ 0) : spectrum C C = 1 := by
  unfold spectrum
  exact div_self h

theorem half (C : ℝ) (h : C ≠ 0) : spectrum C (2 * C) = 1 / 2 := by
  unfold spectrum
  field_simp

theorem extract (C f : ℝ) (h : f ≠ 0) : spectrum C f * f = C := by
  unfold spectrum
  exact div_mul_cancel₀ C h

end GppFlickerNoise

end

#print axioms GppFlickerNoise.unit
#print axioms GppFlickerNoise.half
#print axioms GppFlickerNoise.extract
