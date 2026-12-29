/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Rayleigh criterion, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Angle form stated;
equal, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppRayleighCriterion

def angle (lam D : ℝ) : ℝ := 122 * lam / (100 * D)

theorem equal (lam : ℝ) (h : lam ≠ 0) : angle lam lam = 122 / 100 := by
  unfold angle
  field_simp
  ring

theorem double_D (lam D : ℝ) : angle lam (2 * D) = angle lam D / 2 := by
  unfold angle
  ring

theorem extract (lam D : ℝ) (h : D ≠ 0) : angle lam D * D = 122 * lam / 100 := by
  unfold angle
  field_simp
  ring

end GppRayleighCriterion

end

#print axioms GppRayleighCriterion.equal
#print axioms GppRayleighCriterion.double_D
#print axioms GppRayleighCriterion.extract
