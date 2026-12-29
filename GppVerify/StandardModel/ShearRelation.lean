/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Shear relation, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Shear modulus form stated;
zero, half and extraction cases exact. Materials prose only.
-/

noncomputable section

namespace GppShearRelation

def shearMod (E nu : ℝ) : ℝ := E / (2 * (1 + nu))

theorem nu_zero (E : ℝ) : shearMod E 0 = E / 2 := by
  unfold shearMod
  ring

theorem nu_half (E : ℝ) : shearMod E (1 / 2) = E / 3 := by
  unfold shearMod
  ring

theorem extract (E nu : ℝ) (h : 1 + nu ≠ 0) :
    2 * shearMod E nu * (1 + nu) = E := by
  unfold shearMod
  field_simp
  ring

end GppShearRelation

end

#print axioms GppShearRelation.nu_zero
#print axioms GppShearRelation.nu_half
#print axioms GppShearRelation.extract
