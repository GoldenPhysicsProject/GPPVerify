/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Effective aperture, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Aperture form stated with
constant absorbed; unit, zero and doubling cases exact.
Optics prose only.
-/

noncomputable section

namespace GppEffectiveAperture

def aperture (C lam G : ℝ) : ℝ := C * lam ^ 2 * G

theorem unit_gain (C lam : ℝ) : aperture C lam 1 = C * lam ^ 2 := by
  unfold aperture
  ring

theorem zero_gain (C lam : ℝ) : aperture C lam 0 = 0 := by
  unfold aperture
  ring

theorem double_gain (C lam G : ℝ) :
    aperture C lam (2 * G) = 2 * aperture C lam G := by
  unfold aperture
  ring

end GppEffectiveAperture

end

#print axioms GppEffectiveAperture.unit_gain
#print axioms GppEffectiveAperture.zero_gain
#print axioms GppEffectiveAperture.double_gain
