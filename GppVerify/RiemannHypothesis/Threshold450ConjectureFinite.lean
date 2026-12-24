/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ComplexCountertermConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Threshold 450 conjecture, finite layer

Touchstone N=100 kill, BamBam crossing, Daniel
2026-12-24: N=450 c=1/10 condition holds tight,
log 451 + 2 sqrt 450 log 450 <= (log 2 - 1/10) 450.
log 450 = log 2 + 2 log 3 + 2 log 5 d9 bounds,
log 451 <= log 450 + 1/450, sqrt 450 < 21.22.
Failure log: fractional exp bound vehicle wrong,
prime decomposition exact. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold450ConjectureFinite

theorem log450_lt : Real.log 450 < 6.11 := by
  have h : Real.log (450 : ℝ)
      = Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
    have h2 : (450 : ℝ) = 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9,
    Real.log_five_lt_d9]

theorem log451_lt : Real.log 451 < 6.12 := by
  have h1 : Real.log (451 : ℝ)
      = Real.log 450 + Real.log (451 / 450) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (451 / 450 : ℝ) ≤ 1 / 450 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 451 / 450 by norm_num)
    linarith [h]
  linarith [log450_lt, h1, h2]

theorem threshold_450 :
    Real.log (450 + 1) + 2 * Real.sqrt 450 * Real.log 450
      ≤ (Real.log 2 - 1 / 10) * 450 := by
  have hsqrt : Real.sqrt (450 : ℝ) < 21.22 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog450pos : 0 ≤ Real.log 450 :=
    Real.log_nonneg (by norm_num)
  have hterm : 2 * Real.sqrt 450 * Real.log 450
      ≤ 2 * 21.22 * 6.11 := by
    apply mul_le_mul _ log450_lt.le hlog450pos (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [log451_lt, hterm, Real.log_two_gt_d9]

end GppThreshold450ConjectureFinite

end

#print axioms GppThreshold450ConjectureFinite.threshold_450
