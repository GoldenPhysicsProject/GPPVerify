/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WeightLowerBound
import GppVerify.RiemannHypothesis.EcorrScalingEstimates
import Mathlib.Tactic

/-!
# Actual archimedean weight shell bound

Actual archimedean weight `rhoBar` satisfies reciprocal shell
bound eventually (`exists_rhoBar_inv_le`): logarithmic lower
bound in tree, `log (1 + |t|) - K0 <= rhoBar t`, exceeds one at
large frequency, while reciprocal is below one.  Near zero
weight is negative, so eventual form is exact scope; shells
below threshold are separate finite piece.  Heuristic reading:
shifted control fails prime-lag matching earlier, at prime
step.
-/

noncomputable section

namespace GppActualArchWeight

open GppPacketPairing

/-- Actual arch weight eventually above reciprocal. -/
theorem exists_rhoBar_inv_le :
    ∃ T : ℝ, 3 ≤ T ∧ ∀ t : ℝ, T ≤ t → 1 / t ≤ rhoBar t := by
  obtain ⟨K0, hK0⟩ := GppEcorrScaling.rhoBar_lower
  refine ⟨max 3 (Real.exp (K0 + 1)), le_max_left _ _, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := le_trans (le_max_left _ _) ht
  have htexp : Real.exp (K0 + 1) ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := by linarith
  have hlog : K0 + 1 ≤ Real.log (1 + |t|) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have habs : |t| = t := abs_of_pos htpos
    rw [habs]
    linarith [htexp]
  have hrho := hK0 t
  have h1 : 1 / t ≤ 1 := by
    rw [div_le_one htpos]
    linarith
  linarith

end GppActualArchWeight

end

#print axioms GppActualArchWeight.exists_rhoBar_inv_le
