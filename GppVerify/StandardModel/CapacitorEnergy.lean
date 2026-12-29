/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Capacitor energy, finite exact form

Dynamics joint (Daniel, 2026-12-28). Energy form stated; doubling,
sign invariance and zero control exact. Circuit prose only.
-/

noncomputable section

namespace GppCapacitorEnergy

def energy (C V : ℝ) : ℝ := (1 / 2) * C * V ^ 2

theorem doubling (C V : ℝ) :
    energy C (2 * V) = 4 * energy C V := by
  unfold energy
  ring

theorem sign_invariant (C V : ℝ) :
    energy C (-V) = energy C V := by
  unfold energy
  ring

theorem zero_control (V : ℝ) : energy 0 V = 0 := by
  unfold energy
  ring

end GppCapacitorEnergy

end

#print axioms GppCapacitorEnergy.doubling
#print axioms GppCapacitorEnergy.sign_invariant
#print axioms GppCapacitorEnergy.zero_control
