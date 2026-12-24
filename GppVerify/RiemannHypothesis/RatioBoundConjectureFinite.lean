/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThetaIdentificationConjectureFinite
import Mathlib.Tactic

/-!
# Ratio bound conjecture, finite layer

Touchstone monotone step, BamBam ratio, Daniel
2026-12-24: (log n + 2)/sqrt n <= 39/100 n>=443
conditional primeCoeff antitone tail plus numeric
443 bound datum. Failure log: sqrt_le_left name,
field_simp sq_sqrt, mul_le_mul side goals collected.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppRatioBoundConjectureFinite

open GppPrimeCoeffOrderConjectureFinite

theorem ratio_bound_of_antitone {n : ℝ} (hn : 443 ≤ n)
    (htail : AntitoneOn primeCoeff (Set.Ici (Real.exp 2)))
    (h443 : (Real.log 443 + 2) / Real.sqrt 443 ≤ 39 / 100) :
    (Real.log n + 2) / Real.sqrt n ≤ 39 / 100 := by
  have hexp : Real.exp 2 < 443 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : Real.exp 1 < 2.72 := by
      have h := Real.exp_one_lt_d9
      linarith [h]
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [h2, h3]
  have hcoeff : primeCoeff n ≤ primeCoeff 443 :=
    htail (Set.mem_Ici.mpr hexp.le)
      (Set.mem_Ici.mpr (le_trans hexp.le hn)) hn
  have hsqrt : Real.sqrt 443 ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt hn
  have hs443 : 0 < Real.sqrt 443 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hsn : 0 < Real.sqrt n := lt_of_lt_of_le hs443 hsqrt
  unfold primeCoeff at hcoeff
  have h1 : Real.log n / Real.sqrt n
      ≤ Real.log 443 / Real.sqrt 443 := by
    have h := div_le_div_of_nonneg_right hcoeff (by norm_num : (0:ℝ) ≤ 2)
    convert h using 1 <;> ring
  have h2 : 2 / Real.sqrt n ≤ 2 / Real.sqrt 443 :=
    div_le_div_of_nonneg_left (by norm_num) hs443 hsqrt
  have h3 : (Real.log n + 2) / Real.sqrt n
      = Real.log n / Real.sqrt n + 2 / Real.sqrt n := by ring
  have h4 : (Real.log 443 + 2) / Real.sqrt 443
      = Real.log 443 / Real.sqrt 443 + 2 / Real.sqrt 443 := by ring
  linarith [h1, h2, h3, h4, h443]

end GppRatioBoundConjectureFinite

end

#print axioms GppRatioBoundConjectureFinite.ratio_bound_of_antitone
