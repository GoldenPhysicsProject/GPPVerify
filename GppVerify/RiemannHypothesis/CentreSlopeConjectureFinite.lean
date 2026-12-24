/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ChebyshevThresholdConjectureFinite
import Mathlib.Tactic

/-!
# Centre slope conjecture, finite layer

Bolder centre conjecture, BamBam, Daniel 2026-12-24:
renormalized difference slope magnitude at centre
slopeSum S = sum (log p)^2 / sqrt p, positive,
cutoff monotone growing. Slope never vanishes,
centre crossing transversal every cutoff.
Failure log Touchstone runs 51592903939/51593103329:
222 linarith linear unbounded, 239 induction zero,
327 StrictAnti direction, 337/339 div mismatch,
375/390 log bounds norm_num destroyed, 454 positivity,
457 unknown Real.one_lt_sqrt, 463 log_lt_sub_one
argument. `s = Δ` regardless.
-/

noncomputable section

namespace GppCentreSlopeConjectureFinite

/-- Centre slope magnitude datum. -/
def slopeSum (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (Real.log p) ^ 2 / Real.sqrt p

theorem slopeSum_nonneg (S : Finset ℕ) :
    0 ≤ slopeSum S := by
  unfold slopeSum
  apply Finset.sum_nonneg
  intro p _
  positivity

theorem slopeSum_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    slopeSum S ≤ slopeSum T := by
  unfold slopeSum
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro p _ _
  positivity

theorem slopeSum_two_pos :
    0 < slopeSum {2} := by
  unfold slopeSum
  simp only [Finset.sum_singleton]
  apply div_pos (pow_pos (Real.log_pos (by norm_num)) 2)
  exact Real.sqrt_pos.mpr (by norm_num)

end GppCentreSlopeConjectureFinite

end

#print axioms GppCentreSlopeConjectureFinite.slopeSum_mono
