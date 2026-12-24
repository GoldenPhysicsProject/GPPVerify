/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.Threshold747ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 746 conjecture, finite layer

Touchstone audit, BamBam N=746, Daniel 2026-12-24:
c=1/5 N=746 killed tight. log 750 > 6.620,
log 746 > 6.6145 ratio, sqrt 746 > 27.313,
LHS > 367.94 RHS < 367.89. Failure log PrimeReturn
line61 no-goals fixed head 582359ea. `s = Δ`.
-/

noncomputable section

namespace GppThreshold746ConjectureFinite

theorem log750_gt : (6.620 : ℝ) < Real.log 750 := by
  have h : Real.log (750 : ℝ)
      = Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    have h2 : (750 : ℝ) = 2 * 3 * 5 ^ 3 := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9,
    Real.log_five_gt_d9]

theorem log746_gt : (6.6145 : ℝ) < Real.log 746 := by
  have h1 : Real.log (746 : ℝ)
      = Real.log 750 - Real.log (750 / 746) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (750 / 746 : ℝ) ≤ 4 / 746 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 750 / 746 by norm_num)
    linarith [h]
  linarith [log750_gt, h1, h2]

theorem threshold_746_kill :
    ¬ Real.log (746 + 1) + 2 * Real.sqrt 746 * Real.log 746
      ≤ (Real.log 2 - 1 / 5) * 746 := by
  intro hle
  have hsqrt : (27.313 : ℝ) < Real.sqrt 746 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlog747 : Real.log 746 < Real.log 747 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hterm : 2 * 27.313 * 6.6145
      < 2 * Real.sqrt 746 * Real.log 746 := by
    have hprod := mul_pos (sub_pos.mpr hsqrt)
      (sub_pos.mpr log746_gt)
    nlinarith [hprod, hsqrt, log746_gt]
  norm_num only [Nat.cast_ofNat] at hle
  linarith [hle, hterm, hlog747, log746_gt, Real.log_two_lt_d9]

end GppThreshold746ConjectureFinite

end

#print axioms GppThreshold746ConjectureFinite.threshold_746_kill
