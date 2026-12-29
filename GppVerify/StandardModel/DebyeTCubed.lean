/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Debye T-cubed law, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Heat-capacity form stated;
doubling, zero and extraction cases exact. Statistical prose only.
-/

noncomputable section

namespace GppDebyeTCubed

def heatCap (a T : ℝ) : ℝ := a * T ^ 3

theorem double_T (a T : ℝ) : heatCap a (2 * T) = 8 * heatCap a T := by
  unfold heatCap
  ring

theorem T_zero (a : ℝ) : heatCap a 0 = 0 := by
  unfold heatCap
  simp

theorem extract (a T : ℝ) (hT : T ≠ 0) : heatCap a T / T ^ 3 = a := by
  unfold heatCap
  field_simp

end GppDebyeTCubed

end

#print axioms GppDebyeTCubed.double_T
#print axioms GppDebyeTCubed.T_zero
#print axioms GppDebyeTCubed.extract
