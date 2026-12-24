/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound747ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 1393 conjecture, finite layer

Touchstone crossings, BamBam c=3/10, Daniel 2026-12-24:
N=1393 holds margin 0.037, N=1392 killed margin
0.108 numeric. log 1400 decomposition vehicle,
log 7 < 1.94591 datum named exact, ratio bounds
log1393 log1394, sqrt1393 < 37.323. Failure log
PrimeReturn line61 fixed verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppThreshold1393ConjectureFinite

theorem threshold_1393_of_log7 (h7 : Real.log 7 < 1.94591) :
    Real.log (1393 + 1) + 2 * Real.sqrt 1393 * Real.log 1393
      ≤ (Real.log 2 - 3 / 10) * 1393 := by
  have h1400 : Real.log (1400 : ℝ) < 7.2443 := by
    have h : Real.log (1400 : ℝ)
        = 3 * Real.log 2 + 2 * Real.log 5 + Real.log 7 := by
      have h2 : (1400 : ℝ) = 2 ^ 3 * 5 ^ 2 * 7 := by norm_num
      rw [h2, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [h]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, h7]
  have h1393 : Real.log 1393 < 7.2393 := by
    have h1 : Real.log (1393 : ℝ)
        = Real.log 1400 + Real.log (1393 / 1400) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 : Real.log (1393 / 1400 : ℝ) ≤ -7 / 1400 := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1400 / 1393 by norm_num)
      have h3 : Real.log (1400 / 1393 : ℝ)
          = -Real.log (1393 / 1400) := by
        rw [← Real.log_inv]
        norm_num
      rw [h3] at h
      linarith [h]
    linarith [h1400, h1, h2]
  have h1394 : Real.log 1394 < 7.2400 := by
    have h1 : Real.log (1394 : ℝ)
        = Real.log 1400 + Real.log (1394 / 1400) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 : Real.log (1394 / 1400 : ℝ) ≤ -6 / 1400 := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1400 / 1394 by norm_num)
      have h3 : Real.log (1400 / 1394 : ℝ)
          = -Real.log (1394 / 1400) := by
        rw [← Real.log_inv]
        norm_num
      rw [h3] at h
      linarith [h]
    linarith [h1400, h1, h2]
  have hsqrt : Real.sqrt (1393 : ℝ) < 37.323 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hterm : 2 * Real.sqrt 1393 * Real.log 1393
      ≤ 2 * 37.323 * 7.2393 := by
    apply mul_le_mul _ h1393.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [h1394, hterm, Real.log_two_gt_d9]

end GppThreshold1393ConjectureFinite

end

#print axioms GppThreshold1393ConjectureFinite.threshold_1393_of_log7
