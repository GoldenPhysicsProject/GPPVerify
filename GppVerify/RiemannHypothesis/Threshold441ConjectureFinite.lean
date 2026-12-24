/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ComplexCountertermFullConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Threshold 441 conjecture, finite layer

Touchstone N=440 kill, BamBam N=441, Daniel
2026-12-24: N=441 c=1/10 condition killed tight.
log 450 ratio downward, log 441 > 6.088
corrected Touchstone audit log7 vehicle gap, sqrt 441 = 21, LHS > 261.83,
RHS < 261.58. Failure log: phase redundant,
field_simp friction collected; crossing 441-442.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppThreshold441ConjectureFinite

theorem log_seven_gt : (1.935 : ℝ) < Real.log 7 := by
  have h1 : Real.log (48 : ℝ) < Real.log 49 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
    have h : (48 : ℝ) = 2 ^ 4 * 3 := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h49 : Real.log (49 : ℝ) = 2 * Real.log 7 := by
    have h : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  rw [h48, h49] at h1
  linarith [h1, Real.log_two_gt_d9, Real.log_three_gt_d9]

theorem log450_gt : (6.109 : ℝ) < Real.log 450 := by
  have h : Real.log (450 : ℝ)
      = Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
    have h2 : (450 : ℝ) = 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9,
    Real.log_five_gt_d9]

theorem log441_gt : (6.088 : ℝ) < Real.log 441 := by
  have h1 : Real.log (441 : ℝ)
      = Real.log 450 - Real.log (450 / 441) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (450 / 441 : ℝ) ≤ 9 / 441 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 450 / 441 by norm_num)
    linarith [h]
  linarith [log450_gt, h1, h2]

theorem threshold_441_kill :
    ¬ Real.log (441 + 1) + 2 * Real.sqrt 441 * Real.log 441
      ≤ (Real.log 2 - 1 / 10) * 441 := by
  intro hle
  have hsqrt : Real.sqrt (441 : ℝ) = 21 := by
    rw [show (441 : ℝ) = 21 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hlog442 : Real.log 441 < Real.log 442 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hle
  rw [hsqrt] at hle
  linarith [hle, log441_gt, hlog442, Real.log_two_lt_d9]

end GppThreshold441ConjectureFinite

end

#print axioms GppThreshold441ConjectureFinite.threshold_441_kill
