/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.Threshold16668023ConjectureFinite
import Mathlib.Tactic

/-!
# Ratio bound 16668023 conjecture, finite layer

Touchstone crossing, BamBam ratio, Daniel 2026-12-24:
antitone tail plus datum gives ratio <= 5/1000
n>=16668023, monotone c=137/200 vehicle. Failure
log root fix verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppRatioBound16668023ConjectureFinite

open GppPrimeCoeffOrderConjectureFinite

theorem ratio_bound_16668023_of_antitone {n : ℝ} (hn : 16668023 ≤ n)
    (htail : AntitoneOn primeCoeff (Set.Ici (Real.exp 2)))
    (h16668023 : (Real.log 16668023 + 2) / Real.sqrt 16668023 ≤ 5 / 1000) :
    (Real.log n + 2) / Real.sqrt n ≤ 5 / 1000 := by
  have hexp : Real.exp 2 < 16668023 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : Real.exp 1 < 2.72 := by
      linarith [Real.exp_one_lt_d9]
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [h2, h3]
  have hcoeff : primeCoeff n ≤ primeCoeff 16668023 :=
    htail (Set.mem_Ici.mpr hexp.le)
      (Set.mem_Ici.mpr (le_trans hexp.le hn)) hn
  have hsqrt : Real.sqrt 16668023 ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt hn
  have hs : 0 < Real.sqrt 16668023 :=
    Real.sqrt_pos.mpr (by norm_num)
  unfold primeCoeff at hcoeff
  have h1 : Real.log n / Real.sqrt n
      ≤ Real.log 16668023 / Real.sqrt 16668023 := by
    have h := div_le_div_of_nonneg_right hcoeff (by norm_num : (0:ℝ) ≤ 2)
    convert h using 1 <;> ring
  have h2 : 2 / Real.sqrt n ≤ 2 / Real.sqrt 16668023 :=
    div_le_div_of_nonneg_left (by norm_num) hs hsqrt
  have h3 : (Real.log n + 2) / Real.sqrt n
      = Real.log n / Real.sqrt n + 2 / Real.sqrt n := by ring
  have h4 : (Real.log 16668023 + 2) / Real.sqrt 16668023
      = Real.log 16668023 / Real.sqrt 16668023 + 2 / Real.sqrt 16668023 := by ring
  linarith [h1, h2, h3, h4, h16668023]

end GppRatioBound16668023ConjectureFinite

end

#print axioms GppRatioBound16668023ConjectureFinite.ratio_bound_16668023_of_antitone
