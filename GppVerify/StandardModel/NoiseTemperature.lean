/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Noise temperature, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Temperature form stated;
ideal, unit and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppNoiseTemperature

def te (F T0 : ℝ) : ℝ := (F - 1) * T0

theorem ideal (T0 : ℝ) : te 1 T0 = 0 := by
  unfold te
  ring

theorem unit (T0 : ℝ) : te 2 T0 = T0 := by
  unfold te
  ring

theorem control (T0 : ℝ) : te 3 T0 = 2 * T0 := by
  unfold te
  ring

end GppNoiseTemperature

end

#print axioms GppNoiseTemperature.ideal
#print axioms GppNoiseTemperature.unit
#print axioms GppNoiseTemperature.control
