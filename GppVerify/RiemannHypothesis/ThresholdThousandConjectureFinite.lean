/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ComplexReturnConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Threshold thousand conjecture, finite layer

Touchstone threshold N=10000, BamBam smaller,
Daniel 2026-12-24: N=1000 c=1/10 condition holds,
log 1001 + 2 sqrt 1000 log 1000 <= (log 2 - 1/10) 1000
via log < 7, sqrt <= 32, log 2 > 0.69, margin
455 <= 590. Failure log: none yet, exp bound vehicle.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppThresholdThousandConjectureFinite

theorem log_thousand_lt_seven : Real.log 1000 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h1]
  have h2 : (2.7 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h3 : (2.7 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  norm_num at h3 ⊢
  linarith [h3]

theorem log_thousand_one_lt_seven : Real.log 1001 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h1]
  have h2 : (2.7 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h3 : (2.7 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  norm_num at h3 ⊢
  linarith [h3]

theorem threshold_thousand :
    Real.log (1000 + 1) + 2 * Real.sqrt 1000 * Real.log 1000
      ≤ (Real.log 2 - 1 / 10) * 1000 := by
  have hsqrt : Real.sqrt (1000 : ℝ) ≤ 32 := by
    have h := Real.sqrt_le_sqrt (show (1000 : ℝ) ≤ 1024 by norm_num)
    have h2 : Real.sqrt (1024 : ℝ) = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h2] at h
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog1000pos : 0 ≤ Real.log 1000 :=
    Real.log_nonneg (by norm_num)
  have hcast : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  norm_num only [Nat.cast_ofNat]
  have hterm : 2 * Real.sqrt 1000 * Real.log 1000 ≤ 2 * 32 * 7 := by
    apply mul_le_mul _ log_thousand_lt_seven.le hlog1000pos (by positivity)
    linarith [hsqrt]
  linarith [log_thousand_one_lt_seven, hterm, hlog2]

end GppThresholdThousandConjectureFinite

end

#print axioms GppThresholdThousandConjectureFinite.threshold_thousand
