/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HaarOddnessConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Prime coefficient order conjecture, finite layer

Touchstone conjecture, BamBam turn, Daniel 2026-12-24:
a2 < a3 < a5 for a p = 2 log p / sqrt p. Proved by
squaring and Mathlib log bounds. Failure log: direct
sqrt division comparison is the hard route; squared
form 4 (log p)^2 / p is the clue that makes it numeric.
`s = Δ` regardless; mechanism layer, finite form.
-/

noncomputable section

namespace GppPrimeCoeffOrderConjectureFinite

/-- Prime coefficient datum. -/
def primeCoeff (p : ℝ) : ℝ :=
  2 * Real.log p / Real.sqrt p

theorem primeCoeff_sq {p : ℝ} (hp : 0 < p) :
    primeCoeff p ^ 2 = 4 * Real.log p ^ 2 / p := by
  unfold primeCoeff
  rw [div_pow, Real.sq_sqrt hp.le]
  ring

theorem primeCoeff_pos {p : ℝ} (hp : 1 < p) :
    0 < primeCoeff p := by
  unfold primeCoeff
  exact div_pos (mul_pos (by norm_num) (Real.log_pos hp))
    (Real.sqrt_pos.mpr (lt_trans zero_lt_one hp))

theorem primeCoeff_two_lt_three :
    primeCoeff 2 < primeCoeff 3 := by
  have hsq : primeCoeff 2 ^ 2 < primeCoeff 3 ^ 2 := by
    rw [primeCoeff_sq (by norm_num), primeCoeff_sq (by norm_num)]
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 1.09 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    nlinarith [h2, h2p, h3, sq_nonneg (Real.log 2), sq_nonneg (Real.log 3)]
  exact (sq_lt_sq₀ (primeCoeff_pos (by norm_num)).le
    (primeCoeff_pos (by norm_num)).le).mp hsq

theorem primeCoeff_three_lt_five :
    primeCoeff 3 < primeCoeff 5 := by
  have hsq : primeCoeff 3 ^ 2 < primeCoeff 5 ^ 2 := by
    rw [primeCoeff_sq (by norm_num), primeCoeff_sq (by norm_num)]
    have h3 : Real.log 3 < 1.1 := by linarith [Real.log_three_lt_d9]
    have h3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h5 : 1.6 < Real.log 5 := by linarith [Real.log_five_gt_d9]
    nlinarith [h3, h3p, h5, sq_nonneg (Real.log 3), sq_nonneg (Real.log 5)]
  exact (sq_lt_sq₀ (primeCoeff_pos (by norm_num)).le
    (primeCoeff_pos (by norm_num)).le).mp hsq

end GppPrimeCoeffOrderConjectureFinite

end

#print axioms GppPrimeCoeffOrderConjectureFinite.primeCoeff_two_lt_three
