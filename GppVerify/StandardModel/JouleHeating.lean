/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Joule heating, finite exact form

Dynamics joint (Daniel, 2026-12-28). Power form stated; doubling,
sign invariance and zero control exact. Dissipation prose only.
-/

noncomputable section

namespace GppJouleHeating

def power (I R : ℝ) : ℝ := I ^ 2 * R

theorem doubling (I R : ℝ) :
    power (2 * I) R = 4 * power I R := by
  unfold power
  ring

theorem sign_invariant (I R : ℝ) :
    power (-I) R = power I R := by
  unfold power
  ring

theorem zero_control (I : ℝ) : power I 0 = 0 := by
  unfold power
  ring

end GppJouleHeating

end

#print axioms GppJouleHeating.doubling
#print axioms GppJouleHeating.sign_invariant
#print axioms GppJouleHeating.zero_control
