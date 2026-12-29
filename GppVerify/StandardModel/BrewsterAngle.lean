/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Brewster angle, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Tangent form stated;
equal, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppBrewsterAngle

def tangent (n1 n2 : ℝ) : ℝ := n2 / n1

theorem equal (n : ℝ) (h : n ≠ 0) : tangent n n = 1 := by
  unfold tangent
  field_simp

theorem double_n2 (n1 n2 : ℝ) : tangent n1 (2 * n2) = 2 * tangent n1 n2 := by
  unfold tangent
  ring

theorem extract (n1 n2 : ℝ) (h : n1 ≠ 0) : n1 * tangent n1 n2 = n2 := by
  unfold tangent
  field_simp

end GppBrewsterAngle

end

#print axioms GppBrewsterAngle.equal
#print axioms GppBrewsterAngle.double_n2
#print axioms GppBrewsterAngle.extract
