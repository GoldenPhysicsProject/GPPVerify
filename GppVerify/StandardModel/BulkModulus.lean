/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Bulk modulus, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Bulk modulus form stated;
zero, quarter and extraction cases exact. Materials prose only.
-/

noncomputable section

namespace GppBulkModulus

def bulkMod (E nu : ℝ) : ℝ := E / (3 * (1 - 2 * nu))

theorem nu_zero (E : ℝ) : bulkMod E 0 = E / 3 := by
  unfold bulkMod
  ring

theorem nu_quarter (E : ℝ) : bulkMod E (1 / 4) = 2 * E / 3 := by
  unfold bulkMod
  ring

theorem extract (E nu : ℝ) (h : 1 - 2 * nu ≠ 0) :
    3 * bulkMod E nu * (1 - 2 * nu) = E := by
  unfold bulkMod
  field_simp

end GppBulkModulus

end

#print axioms GppBulkModulus.nu_zero
#print axioms GppBulkModulus.nu_quarter
#print axioms GppBulkModulus.extract
