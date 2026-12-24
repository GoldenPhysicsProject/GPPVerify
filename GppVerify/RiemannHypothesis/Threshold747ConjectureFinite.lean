/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThresholdFifthConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 747 conjecture, finite layer

Touchstone crossings, BamBam N=747, Daniel 2026-12-24:
c=1/5 crossing holds tight margin 0.112.
log 750 = log 2 + log 3 + 3 log 5 < 6.621,
log 747, log 748 ratio below, sqrt 747 < 27.332,
LHS < 368.29 RHS > 368.38. Failure log: PrimeReturn
root red pending log approval. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold747ConjectureFinite

theorem log750_lt : Real.log 750 < 6.621 := by
  have h : Real.log (750 : ℝ)
      = Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    have h2 : (750 : ℝ) = 2 * 3 * 5 ^ 3 := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9,
    Real.log_five_lt_d9]

theorem log747_lt : Real.log 747 < 6.617 := by
  have h1 : Real.log (747 : ℝ)
      = Real.log 750 + Real.log (747 / 750) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (747 / 750 : ℝ) ≤ -3 / 750 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 750 / 747 by norm_num)
    have h3 : Real.log (750 / 747 : ℝ) = -Real.log (747 / 750) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log750_lt, h1, h2]

theorem log748_lt : Real.log 748 < 6.618 := by
  have h1 : Real.log (748 : ℝ)
      = Real.log 750 + Real.log (748 / 750) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (748 / 750 : ℝ) ≤ -2 / 750 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 750 / 748 by norm_num)
    have h3 : Real.log (750 / 748 : ℝ) = -Real.log (748 / 750) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log750_lt, h1, h2]

theorem threshold_747 :
    Real.log (747 + 1) + 2 * Real.sqrt 747 * Real.log 747
      ≤ (Real.log 2 - 1 / 5) * 747 := by
  have hsqrt : Real.sqrt (747 : ℝ) < 27.332 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hterm : 2 * Real.sqrt 747 * Real.log 747
      ≤ 2 * 27.332 * 6.617 := by
    apply mul_le_mul _ log747_lt.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [log748_lt, hterm, Real.log_two_gt_d9]

end GppThreshold747ConjectureFinite

end

#print axioms GppThreshold747ConjectureFinite.threshold_747
