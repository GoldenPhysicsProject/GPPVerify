/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Cavity g, finite exact cases

Dynamics joint (Daniel, 2026-12-28). G form stated;
zero, equal and double cases exact. Optics prose only.
-/

noncomputable section

namespace GppCavityG

def g (L R : ℝ) : ℝ := 1 - L / R

theorem zero (R : ℝ) : g 0 R = 1 := by
  unfold g
  ring

theorem equal (R : ℝ) (h : R ≠ 0) : g R R = 0 := by
  unfold g
  field_simp
  ring

theorem double (R : ℝ) (h : R ≠ 0) : g (2 * R) R = -1 := by
  unfold g
  field_simp
  ring

end GppCavityG

end

#print axioms GppCavityG.zero
#print axioms GppCavityG.equal
#print axioms GppCavityG.double
