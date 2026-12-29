/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Seebeck effect, finite exact form

Dynamics joint (Daniel, 2026-12-28). Voltage form stated;
extraction, doubling and zero control exact. Thermoelectric prose
only.
-/

noncomputable section

namespace GppSeebeck

def voltage (S dT : ℝ) : ℝ := -S * dT

theorem extraction {S dT : ℝ} (hd : dT ≠ 0) :
    -voltage S dT / dT = S := by
  unfold voltage
  field_simp

theorem doubling (S dT : ℝ) :
    voltage S (2 * dT) = 2 * voltage S dT := by
  unfold voltage
  ring

theorem zero_control (S : ℝ) : voltage S 0 = 0 := by
  unfold voltage
  ring

end GppSeebeck

end

#print axioms GppSeebeck.extraction
#print axioms GppSeebeck.doubling
#print axioms GppSeebeck.zero_control
