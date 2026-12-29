/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Hooke stress, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Stress form stated;
doubling, zero and extraction cases exact. Materials prose only.
-/

noncomputable section

namespace GppHookeStress

def stress (E eps : ℝ) : ℝ := E * eps

theorem double_eps (E eps : ℝ) : stress E (2 * eps) = 2 * stress E eps := by
  unfold stress
  ring

theorem eps_zero (E : ℝ) : stress E 0 = 0 := by
  unfold stress
  ring

theorem extract (E eps : ℝ) (h : eps ≠ 0) : stress E eps / eps = E := by
  unfold stress
  field_simp

end GppHookeStress

end

#print axioms GppHookeStress.double_eps
#print axioms GppHookeStress.eps_zero
#print axioms GppHookeStress.extract
