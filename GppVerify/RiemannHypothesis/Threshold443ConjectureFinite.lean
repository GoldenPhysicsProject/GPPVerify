/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.Threshold441ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 443 conjecture, finite layer

Touchstone crossing, BamBam N=443, Daniel 2026-12-24:
N=442 killed numeric margin 0.047, N=443 condition
holds margin 0.159. log 443, log 444 below log 450
by ratio log lower bounds, sqrt 443 < 21.048.
Failure log: equality phase congruence collected;
crossing exact between 442 and 443. `s = Δ`.
-/

noncomputable section

namespace GppThreshold443ConjectureFinite

open GppThreshold450ConjectureFinite

theorem log443_lt : Real.log 443 < 6.095 := by
  have h1 : Real.log (443 : ℝ)
      = Real.log 450 + Real.log (443 / 450) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (443 / 450 : ℝ) ≤ -7 / 450 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 450 / 443 by norm_num)
    have h3 : Real.log (450 / 443 : ℝ) = -Real.log (443 / 450) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log450_lt, h1, h2]

theorem log444_lt : Real.log 444 < 6.097 := by
  have h1 : Real.log (444 : ℝ)
      = Real.log 450 + Real.log (444 / 450) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (444 / 450 : ℝ) ≤ -6 / 450 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 450 / 444 by norm_num)
    have h3 : Real.log (450 / 444 : ℝ) = -Real.log (444 / 450) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log450_lt, h1, h2]

theorem threshold_443 :
    Real.log (443 + 1) + 2 * Real.sqrt 443 * Real.log 443
      ≤ (Real.log 2 - 1 / 10) * 443 := by
  have hsqrt : Real.sqrt (443 : ℝ) < 21.048 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlogpos : 0 ≤ Real.log 443 :=
    Real.log_nonneg (by norm_num)
  have hterm : 2 * Real.sqrt 443 * Real.log 443
      ≤ 2 * 21.048 * 6.095 := by
    apply mul_le_mul _ log443_lt.le hlogpos (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [log444_lt, hterm, Real.log_two_gt_d9]

end GppThreshold443ConjectureFinite

end

#print axioms GppThreshold443ConjectureFinite.threshold_443
