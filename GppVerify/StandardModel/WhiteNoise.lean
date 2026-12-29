/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# White noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Spectrum form stated;
two frequencies and control exact. Optics prose only.
-/

noncomputable section

namespace GppWhiteNoise

def spectrum (C _f : ℝ) : ℝ := C

theorem one (C : ℝ) : spectrum C 1 = C := rfl

theorem two (C : ℝ) : spectrum C 2 = C := rfl

theorem control (f : ℝ) : spectrum 0 f = 0 := rfl

end GppWhiteNoise

end

#print axioms GppWhiteNoise.one
#print axioms GppWhiteNoise.two
#print axioms GppWhiteNoise.control
