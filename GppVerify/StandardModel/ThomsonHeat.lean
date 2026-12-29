/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Thomson heat, finite exact form

Dynamics joint (Daniel, 2026-12-28). Heat form stated; sign flip,
doubling and zero control exact. Thermoelectric prose only.
-/

noncomputable section

namespace GppThomsonHeat

def heat (tau J dT : ℝ) : ℝ := -tau * J * dT

theorem sign_flip (tau J dT : ℝ) :
    heat tau (-J) dT = -heat tau J dT := by
  unfold heat
  ring

theorem doubling (tau J dT : ℝ) :
    heat tau (2 * J) dT = 2 * heat tau J dT := by
  unfold heat
  ring

theorem zero_control (tau dT : ℝ) : heat tau 0 dT = 0 := by
  unfold heat
  ring

end GppThomsonHeat

end

#print axioms GppThomsonHeat.sign_flip
#print axioms GppThomsonHeat.doubling
#print axioms GppThomsonHeat.zero_control
