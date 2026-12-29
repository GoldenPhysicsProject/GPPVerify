/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Thermal noise power, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Power form stated with
constant absorbed; zero and doubling cases exact. Optics prose only.
-/

noncomputable section

namespace GppThermalNoisePower

def power (C T B : ℝ) : ℝ := C * T * B

theorem zero_temp (C B : ℝ) : power C 0 B = 0 := by
  unfold power
  ring

theorem zero_band (C T : ℝ) : power C T 0 = 0 := by
  unfold power
  ring

theorem double_band (C T B : ℝ) : power C T (2 * B) = 2 * power C T B := by
  unfold power
  ring

end GppThermalNoisePower

end

#print axioms GppThermalNoisePower.zero_temp
#print axioms GppThermalNoisePower.zero_band
#print axioms GppThermalNoisePower.double_band
