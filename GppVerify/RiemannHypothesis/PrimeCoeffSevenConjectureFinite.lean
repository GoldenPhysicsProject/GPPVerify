/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CentreUniquenessConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Prime coefficient seven conjecture, finite layer

Touchstone failure log: Mathlib has log_five bounds, no
log_seven in grep. BamBam turn, Daniel 2026-12-24:
derive log 7 bound from log 2 and log 3 via 49 > 48,
2 log 7 = log 49 > log 48 = 4 log 2 + log 3, hence
log 7 > 1.92, and a5 < a7 by squaring. Failure is data:
missing bound was not missing mathematics, it was
composite-prime comparison. `s = Δ` regardless.
-/

noncomputable section

namespace GppPrimeCoeffSevenConjectureFinite

open GppPrimeCoeffOrderConjectureFinite

theorem log_seven_gt :
    1.92 < Real.log 7 := by
  have h49 : Real.log 48 < Real.log 49 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h48 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    have e1 : (48 : ℝ) = 2 ^ 4 * 3 := by norm_num
    rw [e1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have h49' : Real.log 49 = 2 * Real.log 7 := by
    have e2 : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [e2, Real.log_pow]
    norm_num
  rw [h48, h49'] at h49
  have h2 : 0.693 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : 1.098 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  linarith [h49, h2, h3]

theorem primeCoeff_five_lt_seven :
    primeCoeff 5 < primeCoeff 7 := by
  have hsq : primeCoeff 5 ^ 2 < primeCoeff 7 ^ 2 := by
    rw [primeCoeff_sq (by norm_num), primeCoeff_sq (by norm_num)]
    have h5 : Real.log 5 < 1.61 := by linarith [Real.log_five_lt_d9]
    have h5p : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h7 : 1.92 < Real.log 7 := log_seven_gt
    nlinarith [h5, h5p, h7, sq_nonneg (Real.log 5), sq_nonneg (Real.log 7)]
  exact (sq_lt_sq₀ (primeCoeff_pos (by norm_num)).le
    (primeCoeff_pos (by norm_num)).le).mp hsq

end GppPrimeCoeffSevenConjectureFinite

end

#print axioms GppPrimeCoeffSevenConjectureFinite.primeCoeff_five_lt_seven
