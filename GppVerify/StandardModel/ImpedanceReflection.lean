/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Impedance reflection, finite exact form

Dynamics joint (Daniel, 2026-12-28). Reflection coefficient stated;
matched, short and triple-load values exact. Transmission prose
only.
-/

noncomputable section

namespace GppImpedanceReflection

def gamma (ZL Z0 : ℝ) : ℝ := (ZL - Z0) / (ZL + Z0)

theorem matched {Z : ℝ} (hZ : Z ≠ 0) : gamma Z Z = 0 := by
  unfold gamma
  field_simp

theorem short {Z0 : ℝ} (hZ : Z0 ≠ 0) : gamma 0 Z0 = -1 := by
  unfold gamma
  field_simp

theorem triple {Z0 : ℝ} (hZ : Z0 ≠ 0) :
    gamma (3 * Z0) Z0 = 1 / 2 := by
  unfold gamma
  field_simp
  ring

end GppImpedanceReflection

end

#print axioms GppImpedanceReflection.matched
#print axioms GppImpedanceReflection.short
#print axioms GppImpedanceReflection.triple
