/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# A2 Cartan determinant, finite exact form

Langlands joint (Daniel, 2026-12-28). Cartan entries and quadratic
form stated; determinant, inverse entry, diagonal control exact.
Root lattice prose only.
-/

noncomputable section

namespace GppA2Cartan

def determinant : ℚ := 2 * 2 - (-1) * (-1)
def quadForm (a b : ℚ) : ℚ := 2 * (a ^ 2 - a * b + b ^ 2)

theorem det_eq : determinant = 3 := by
  unfold determinant
  norm_num

theorem inverse_entry : (2 : ℚ) * (2 / 3) + (-1) * (1 / 3) = 1 := by
  norm_num

theorem diagonal (a : ℚ) : quadForm a a = 2 * a ^ 2 := by
  unfold quadForm
  ring

theorem control_offdiag : quadForm 1 0 ≠ 0 := by
  unfold quadForm
  norm_num

end GppA2Cartan

end

#print axioms GppA2Cartan.det_eq
#print axioms GppA2Cartan.inverse_entry
#print axioms GppA2Cartan.diagonal
#print axioms GppA2Cartan.control_offdiag
