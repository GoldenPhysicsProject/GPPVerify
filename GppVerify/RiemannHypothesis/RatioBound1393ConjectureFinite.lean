/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.Threshold1393ConjectureFinite
import Mathlib.Tactic

/-!
# Ratio bound 1393 conjecture, finite layer

Touchstone c=3/10 both sides, BamBam ratio,
Daniel 2026-12-24: antitone tail plus 1393 datum
gives (log n + 2)/sqrt n <= 25/100 n>=1393,
monotone c=3/10 vehicle. Failure log first-order
ratio too loose tight hold, exp series clue;
PrimeReturn fix verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppRatioBound1393ConjectureFinite

open GppPrimeCoeffOrderConjectureFinite

theorem ratio_bound_1393_of_antitone {n : ℝ} (hn : 1393 ≤ n)
    (htail : AntitoneOn primeCoeff (Set.Ici (Real.exp 2)))
    (h1393 : (Real.log 1393 + 2) / Real.sqrt 1393 ≤ 25 / 100) :
    (Real.log n + 2) / Real.sqrt n ≤ 25 / 100 := by
  have hexp : Real.exp 2 < 1393 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : Real.exp 1 < 2.72 := by
      linarith [Real.exp_one_lt_d9]
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [h2, h3]
  have hcoeff : primeCoeff n ≤ primeCoeff 1393 :=
    htail (Set.mem_Ici.mpr hexp.le)
      (Set.mem_Ici.mpr (le_trans hexp.le hn)) hn
  have hsqrt : Real.sqrt 1393 ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt hn
  have hs : 0 < Real.sqrt 1393 :=
    Real.sqrt_pos.mpr (by norm_num)
  unfold primeCoeff at hcoeff
  have h1 : Real.log n / Real.sqrt n
      ≤ Real.log 1393 / Real.sqrt 1393 := by
    have h := div_le_div_of_nonneg_right hcoeff (by norm_num : (0:ℝ) ≤ 2)
    convert h using 1 <;> ring
  have h2 : 2 / Real.sqrt n ≤ 2 / Real.sqrt 1393 :=
    div_le_div_of_nonneg_left (by norm_num) hs hsqrt
  have h3 : (Real.log n + 2) / Real.sqrt n
      = Real.log n / Real.sqrt n + 2 / Real.sqrt n := by ring
  have h4 : (Real.log 1393 + 2) / Real.sqrt 1393
      = Real.log 1393 / Real.sqrt 1393 + 2 / Real.sqrt 1393 := by ring
  linarith [h1, h2, h3, h4, h1393]

end GppRatioBound1393ConjectureFinite

end

#print axioms GppRatioBound1393ConjectureFinite.ratio_bound_1393_of_antitone
