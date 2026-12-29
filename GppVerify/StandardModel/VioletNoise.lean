/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Violet noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Spectrum form stated;
one, two and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppVioletNoise

def spectrum (C f : ℝ) : ℝ := C * f ^ 2

theorem one (C : ℝ) : spectrum C 1 = C := by
  unfold spectrum
  ring

theorem two (C : ℝ) : spectrum C 2 = 4 * C := by
  unfold spectrum
  ring

theorem control (f : ℝ) : spectrum 0 f = 0 := by
  unfold spectrum
  ring

end GppVioletNoise

end

#print axioms GppVioletNoise.one
#print axioms GppVioletNoise.two
#print axioms GppVioletNoise.control
