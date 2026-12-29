/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Compton shift, finite angle values

Dynamics joint (Daniel, 2026-12-28). Shift form stated; forward,
right-angle, backscatter and bound exact. Derivation prose only.
-/

noncomputable section

namespace GppCompton

def shift (λC c : ℝ) : ℝ := λC * (1 - c)

theorem forward (λC : ℝ) : shift λC 1 = 0 := by
  unfold shift
  ring

theorem right_angle (λC : ℝ) : shift λC 0 = λC := by
  unfold shift
  ring

theorem backscatter (λC : ℝ) : shift λC (-1) = 2 * λC := by
  unfold shift
  ring

theorem bound {λC c : ℝ} (hλ : 0 ≤ λC) (hc : -1 ≤ c) :
    shift λC c ≤ 2 * λC := by
  unfold shift
  nlinarith

end GppCompton

end

#print axioms GppCompton.forward
#print axioms GppCompton.right_angle
#print axioms GppCompton.backscatter
#print axioms GppCompton.bound
