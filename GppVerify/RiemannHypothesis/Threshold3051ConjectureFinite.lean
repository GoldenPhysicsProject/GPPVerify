/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound1393ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 3051 conjecture, finite layer

Touchstone c=3/10 all, BamBam c=2/5, Daniel
2026-12-24: N=3051 holds margin 0.029, N=3050
killed margin 0.082 numeric. log3072=10log2+log3
ratio bounds, sqrt3051<55.236. Failure log
PrimeReturn fix verdict pending consolidated
watcher. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppThreshold3051ConjectureFinite

theorem log3072_lt : Real.log 3072 < 8.0301 := by
  have h : Real.log (3072 : ℝ) = 10 * Real.log 2 + Real.log 3 := by
    have h2 : (3072 : ℝ) = 2 ^ 10 * 3 := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

theorem log3051_lt : Real.log 3051 < 8.0233 := by
  have h1 : Real.log (3051 : ℝ)
      = Real.log 3072 + Real.log (3051 / 3072) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (3051 / 3072 : ℝ) ≤ -21 / 3072 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 3072 / 3051 by norm_num)
    have h3 : Real.log (3072 / 3051 : ℝ)
        = -Real.log (3051 / 3072) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log3072_lt, h1, h2]

theorem log3052_lt : Real.log 3052 < 8.0237 := by
  have h1 : Real.log (3052 : ℝ)
      = Real.log 3072 + Real.log (3052 / 3072) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (3052 / 3072 : ℝ) ≤ -20 / 3072 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 3072 / 3052 by norm_num)
    have h3 : Real.log (3072 / 3052 : ℝ)
        = -Real.log (3052 / 3072) := by
      rw [← Real.log_inv]
      norm_num
    rw [h3] at h
    linarith [h]
  linarith [log3072_lt, h1, h2]

theorem threshold_3051 :
    Real.log (3051 + 1) + 2 * Real.sqrt 3051 * Real.log 3051
      ≤ (Real.log 2 - 2 / 5) * 3051 := by
  have hsqrt : Real.sqrt (3051 : ℝ) < 55.236 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hterm : 2 * Real.sqrt 3051 * Real.log 3051
      ≤ 2 * 55.236 * 8.0233 := by
    apply mul_le_mul _ log3051_lt.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [log3052_lt, hterm, Real.log_two_gt_d9]

end GppThreshold3051ConjectureFinite

end

#print axioms GppThreshold3051ConjectureFinite.threshold_3051
