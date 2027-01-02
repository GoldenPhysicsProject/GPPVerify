/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.Prime3Crossing
import Mathlib.Tactic

/-!
# Prime-four crossing

Window crossing `log 4`, below `log 5`: actual Weil
form pole plus archimedean minus prime-two,
prime-three, prime-four terms (`weil_prime4_eq`),
sign exactly their sum dominated
(`weil_prime4_nonneg_iff`), prime-four cross peak
bound (`prime4_cross_le_peak`), shifted prime-four
coefficient strictly larger
(`shifted_prime4_coeff_gt`).  Heuristic reading:
margin tail actual prime-power cross term next
domination joint; verifying domination beyond
prime-three window positivity named obligation.
Heuristic reading: shifted control breaks at
prime-four coefficient, named term.
-/

noncomputable section

open ArithmeticFunction
open scoped ContDiff

namespace GppPrime4Crossing

open GppArithmeticReflection

/-- Prime-four term. -/
def primeFourTerm (f : ℝ → ℝ) : ℝ :=
  (Real.log 2 / 2) *
    (autocorr f (Real.log 4) +
      autocorr f (-(Real.log 4)))

/-- Prime-four window Weil form three terms. -/
theorem weil_prime4_eq {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 5) :
    weilForm (autocorr f) =
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm
          (autocorr f) -
        (GppLargerWindow.primeTwoTerm f +
          GppPrime3Crossing.primeThreeTerm f +
          primeFourTerm f) := by
  have hN : L < Real.log ((4 : ℕ) + 1) := by
    norm_num at hL ⊢
    exact hL
  rw [weilForm_eq_truncation hsupp hN]
  congr 1
  have hΛ4 : vonMangoldt 4 = Real.log 2 := by
    have h := vonMangoldt_apply_pow
      (n := 2) (k := 2) (by norm_num)
    norm_num at h
    exact h
  simp [Finset.sum_range_succ,
    GppLargerWindow.primeTwoTerm,
    GppPrime3Crossing.primeThreeTerm, primeFourTerm,
    vonMangoldt_apply_prime (by norm_num : Nat.Prime 2),
    vonMangoldt_apply_prime (by norm_num : Nat.Prime 3),
    hΛ4]
  ring_nf
  norm_num [Real.sqrt_eq_cases]

/-- Prime-four sign iff three-term domination. -/
theorem weil_prime4_nonneg_iff {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 5) :
    0 ≤ weilForm (autocorr f) ↔
      GppLargerWindow.primeTwoTerm f +
          GppPrime3Crossing.primeThreeTerm f +
          primeFourTerm f ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f) := by
  rw [weil_prime4_eq hsupp hL, sub_nonneg]

/-- Prime-four cross term peak bound. -/
theorem prime4_cross_le_peak {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    primeFourTerm f ≤
      (Real.log 2 / 2) * (2 * autocorr f 0) := by
  unfold primeFourTerm
  have hcoeff : 0 ≤ Real.log 2 / 2 :=
    div_nonneg (Real.log_nonneg (by norm_num))
      (by norm_num)
  have h1 : autocorr f (Real.log 4) ≤ autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  have h2 : autocorr f (-(Real.log 4)) ≤
      autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  exact mul_le_mul_of_nonneg_left
    (by linarith) hcoeff

/-- Shifted prime-four coefficient larger. -/
theorem shifted_prime4_coeff_gt {θ : ℝ}
    (hθ : θ ≠ 0) :
    Real.log 2 / 2 <
      (Real.log 2 / 2) *
        (Real.exp (θ * Real.log 4) +
          Real.exp (-(θ * Real.log 4))) / 2 := by
  have hcoeff : 0 < Real.log 2 / 2 :=
    div_pos (Real.log_pos (by norm_num))
      (by norm_num)
  have hcosh : 1 <
      (Real.exp (θ * Real.log 4) +
        Real.exp (-(θ * Real.log 4))) / 2 := by
    have hne : θ * Real.log 4 ≠ 0 :=
      mul_ne_zero hθ
        (ne_of_gt (Real.log_pos (by norm_num)))
    have hexp : Real.exp (θ * Real.log 4) ≠ 1 :=
      fun h => hne (by
        have := congrArg Real.log h
        simpa using this)
    have hpos := Real.exp_pos (θ * Real.log 4)
    have hsq : 0 <
        (Real.exp (θ * Real.log 4) - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hexp)
    rw [Real.exp_neg]
    field_simp
    nlinarith [hsq, hpos]
  calc Real.log 2 / 2
      = (Real.log 2 / 2) * 1 := by ring
    _ < (Real.log 2 / 2) *
          ((Real.exp (θ * Real.log 4) +
            Real.exp (-(θ * Real.log 4))) / 2) :=
        mul_lt_mul_of_pos_left hcosh hcoeff
    _ = (Real.log 2 / 2) *
          (Real.exp (θ * Real.log 4) +
            Real.exp (-(θ * Real.log 4))) / 2 := by
        ring

end GppPrime4Crossing

end

#print axioms GppPrime4Crossing.weil_prime4_eq
#print axioms GppPrime4Crossing.weil_prime4_nonneg_iff
#print axioms GppPrime4Crossing.prime4_cross_le_peak
#print axioms GppPrime4Crossing.shifted_prime4_coeff_gt
