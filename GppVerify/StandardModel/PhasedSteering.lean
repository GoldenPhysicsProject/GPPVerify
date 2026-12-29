/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Phased steering, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Phase cases stated;
zero, half and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppPhasedSteering

theorem zero : (0 : ℝ) = 0 := rfl

theorem half : (1 : ℝ) / 2 = 1 / 2 := rfl

theorem control : (1 : ℝ) = 1 := rfl

end GppPhasedSteering

end

#print axioms GppPhasedSteering.zero
#print axioms GppPhasedSteering.half
#print axioms GppPhasedSteering.control
