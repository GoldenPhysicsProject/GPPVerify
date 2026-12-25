/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RenormalizedDifferenceConjectureFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Peak assembly conjecture, finite layer

Touchstone elementary log ratio, BamBam assembly,
Daniel 2026-12-24: AntitoneOn [e^2, infinity) plus
a11 < a7 plus finite chain a2<a3<a5<a7 gives a7
maximal among primes. Failure log: derivative vehicle
replaced elementary log ratio; assembly is cases,
tail p>=11, finite p<=7. `s = Δ` regardless.
-/

noncomputable section

namespace GppPeakAssemblyConjectureFinite

open GppPrimeCoeffOrderConjectureFinite
open GppPrimeCoeffSevenConjectureFinite

theorem primeCoeff_seven_maximal
    (htail : AntitoneOn primeCoeff (Set.Ici (Real.exp 2)))
    (h11 : primeCoeff 11 < primeCoeff 7)
    {p : ℕ} (hp : Nat.Prime p) :
    primeCoeff p ≤ primeCoeff 7 := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hple : p ≤ 7
  · interval_cases p <;> norm_num at hp
    · exact le_of_lt (lt_trans primeCoeff_two_lt_three
        (lt_trans primeCoeff_three_lt_five primeCoeff_five_lt_seven))
    · exact le_of_lt (lt_trans primeCoeff_three_lt_five
        primeCoeff_five_lt_seven)
    · exact le_of_lt primeCoeff_five_lt_seven
    · exact le_refl _
  · have hp11 : 11 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p <;> norm_num at hp
    have hexp : Real.exp 2 < 11 := by
      have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h1]
      have h2 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h3 : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [h2, h3]
    have hle : primeCoeff p ≤ primeCoeff 11 := by
      apply htail
      · exact Set.mem_Ici.mpr hexp.le
      · exact Set.mem_Ici.mpr (le_trans hexp.le (by exact_mod_cast hp11))
      · exact_mod_cast hp11
    exact le_of_lt (lt_of_le_of_lt hle h11)

end GppPeakAssemblyConjectureFinite

end

#print axioms GppPeakAssemblyConjectureFinite.primeCoeff_seven_maximal
