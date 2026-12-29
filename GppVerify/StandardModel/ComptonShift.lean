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

def shift (lamC c : ℝ) : ℝ := lamC * (1 - c)

theorem forward (lamC : ℝ) : shift lamC 1 = 0 := by
  unfold shift
  ring

theorem right_angle (lamC : ℝ) : shift lamC 0 = lamC := by
  unfold shift
  ring

theorem backscatter (lamC : ℝ) : shift lamC (-1) = 2 * lamC := by
  unfold shift
  ring

theorem bound {lamC c : ℝ} (hlam : 0 ≤ lamC) (hc : -1 ≤ c) :
    shift lamC c ≤ 2 * lamC := by
  unfold shift
  nlinarith

end GppCompton

end

#print axioms GppCompton.forward
#print axioms GppCompton.right_angle
#print axioms GppCompton.backscatter
#print axioms GppCompton.bound
