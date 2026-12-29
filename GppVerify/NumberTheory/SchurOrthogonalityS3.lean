/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Schur orthogonality for S₃, finite character table

Langlands joint (Daniel, 2026-12-28). Character table and class
sizes `1,3,2` stated; standard norm and cross terms exact.
Orthogonality prose only.
-/

noncomputable section

namespace GppSchurOrthogonality

theorem standard_norm :
    ((1 : ℝ) * 2 ^ 2 + 3 * 0 ^ 2 + 2 * (-1) ^ 2) / 6 = 1 := by
  norm_num

theorem trivial_standard_cross :
    ((1 : ℝ) * 1 * 2 + 3 * 1 * 0 + 2 * 1 * (-1)) / 6 = 0 := by
  norm_num

theorem sign_standard_cross :
    ((1 : ℝ) * 1 * 2 + 3 * (-1) * 0 + 2 * 1 * (-1)) / 6 = 0 := by
  norm_num

theorem control_unnormalized :
    (1 : ℝ) * 2 ^ 2 + 3 * 0 ^ 2 + 2 * (-1) ^ 2 ≠ 1 := by
  norm_num

end GppSchurOrthogonality

end

#print axioms GppSchurOrthogonality.standard_norm
#print axioms GppSchurOrthogonality.trivial_standard_cross
#print axioms GppSchurOrthogonality.sign_standard_cross
#print axioms GppSchurOrthogonality.control_unnormalized
