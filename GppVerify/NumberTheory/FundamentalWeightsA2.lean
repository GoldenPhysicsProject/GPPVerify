/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fundamental weights of A2, finite pairing form

Langlands joint (Daniel, 2026-12-28). Weight coefficients stated;
pairing entries, sum and control exact. Weight lattice prose only.
-/

noncomputable section

namespace GppFundamentalWeightsA2

theorem pairing_11 : (2 : ℚ) * (2 / 3) + (-1) * (1 / 3) = 1 := by
  norm_num

theorem pairing_12 : (2 : ℚ) * (1 / 3) + (-1) * (2 / 3) = 0 := by
  norm_num

theorem sum_coeffs :
    (2 / 3 + 1 / 3 : ℚ) = 1 ∧ (1 / 3 + 2 / 3 : ℚ) = 1 := by
  constructor <;> norm_num

theorem control_no_third : (2 : ℚ) * 2 + (-1) * 1 ≠ 1 := by
  norm_num

end GppFundamentalWeightsA2

end

#print axioms GppFundamentalWeightsA2.pairing_11
#print axioms GppFundamentalWeightsA2.pairing_12
#print axioms GppFundamentalWeightsA2.sum_coeffs
#print axioms GppFundamentalWeightsA2.control_no_third
