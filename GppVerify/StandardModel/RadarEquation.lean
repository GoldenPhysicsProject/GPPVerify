/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Radar equation, finite exact scaling

Dynamics joint (Daniel, 2026-12-28). Inverse fourth-power form
stated; range, coefficient and zero scaling exact. Antenna prose
only.
-/

noncomputable section

namespace GppRadar

def received (C R : ℝ) : ℝ := C / R ^ 4

theorem double_R (C R : ℝ) (hR : R ≠ 0) :
    received C (2 * R) = received C R / 16 := by
  unfold received
  field_simp
  ring

theorem double_C (C R : ℝ) :
    received (2 * C) R = 2 * received C R := by
  unfold received
  ring

theorem zero_C (R : ℝ) : received 0 R = 0 := by
  unfold received
  simp

end GppRadar

end

#print axioms GppRadar.double_R
#print axioms GppRadar.double_C
#print axioms GppRadar.zero_C
