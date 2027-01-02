/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.Prime2Domination
import Mathlib.Tactic

/-!
# Prime-three crossing

Window crossing `log 3`, below `log 4`: actual Weil
form pole plus archimedean minus prime-two and
prime-three terms (`weil_prime3_eq`), sign exactly
their sum dominated (`weil_prime3_nonneg_iff`),
cross term peak bound (`prime3_cross_le_peak`),
shifted prime-three coefficient strictly larger
(`shifted_prime3_coeff_gt`).  Heuristic reading:
margin tail actual prime-three cross term next
domination joint; verifying domination beyond
prime-two window positivity named obligation.
Heuristic reading: shifted control breaks at
prime-three coefficient, named term.
-/

noncomputable section

open ArithmeticFunction
open scoped ContDiff

namespace GppPrime3Crossing

open GppArithmeticReflection

/-- Prime-three term. -/
def primeThreeTerm (f : ℝ → ℝ) : ℝ :=
  (Real.log 3 / Real.sqrt 3) *
    (autocorr f (Real.log 3) +
      autocorr f (-(Real.log 3)))

/-- Prime-three window Weil form two terms. -/
theorem weil_prime3_eq {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 4) :
    weilForm (autocorr f) =
      poleTerm (autocorr f) +
        GppArchimedeanFloor.archimedeanTerm
          (autocorr f) -
        (GppLargerWindow.primeTwoTerm f +
          primeThreeTerm f) := by
  have hN : L < Real.log ((3 : ℕ) + 1) := by
    norm_num at hL ⊢
    exact hL
  rw [weilForm_eq_truncation hsupp hN]
  congr 1
  simp [Finset.sum_range_succ,
    GppLargerWindow.primeTwoTerm, primeThreeTerm,
    vonMangoldt_apply_prime (by norm_num : Nat.Prime 2),
    vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)]

/-- Prime-three sign iff two-term domination. -/
theorem weil_prime3_nonneg_iff {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 4) :
    0 ≤ weilForm (autocorr f) ↔
      GppLargerWindow.primeTwoTerm f +
          primeThreeTerm f ≤
        poleTerm (autocorr f) +
          GppArchimedeanFloor.archimedeanTerm
            (autocorr f) := by
  rw [weil_prime3_eq hsupp hL, sub_nonneg]

/-- Prime-three cross term peak bound. -/
theorem prime3_cross_le_peak {f : ℝ → ℝ}
    (hf : GppMeyerSpectralWeil.IsTestFunction f) :
    primeThreeTerm f ≤
      (Real.log 3 / Real.sqrt 3) *
        (2 * autocorr f 0) := by
  unfold primeThreeTerm
  have hcoeff : 0 ≤ Real.log 3 / Real.sqrt 3 :=
    div_nonneg (Real.log_nonneg (by norm_num))
      (Real.sqrt_nonneg _)
  have h1 : autocorr f (Real.log 3) ≤ autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  have h2 : autocorr f (-(Real.log 3)) ≤
      autocorr f 0 :=
    le_trans (le_abs_self _)
      (GppRungZeroPositivity.abs_autocorr_le
        hf.1 hf.2 _)
  exact mul_le_mul_of_nonneg_left
    (by linarith) hcoeff

/-- Shifted prime-three coefficient larger. -/
theorem shifted_prime3_coeff_gt {θ : ℝ}
    (hθ : θ ≠ 0) :
    Real.log 3 / Real.sqrt 3 <
      (Real.log 3 / Real.sqrt 3) *
        (Real.exp (θ * Real.log 3) +
          Real.exp (-(θ * Real.log 3))) / 2 := by
  have hcoeff : 0 < Real.log 3 / Real.sqrt 3 :=
    div_pos (Real.log_pos (by norm_num))
      (Real.sqrt_pos.mpr (by norm_num))
  have hcosh : 1 <
      (Real.exp (θ * Real.log 3) +
        Real.exp (-(θ * Real.log 3))) / 2 := by
    have hne : θ * Real.log 3 ≠ 0 :=
      mul_ne_zero hθ
        (ne_of_gt (Real.log_pos (by norm_num)))
    have h1 : (1 : ℝ) < Real.exp (θ * Real.log 3) +
        Real.exp (-(θ * Real.log 3)) - 1 := by
      have hexp : Real.exp (θ * Real.log 3) ≠ 1 :=
        fun h => hne (by
          have := congrArg Real.log h
          simpa using this)
      have hpos := Real.exp_pos (θ * Real.log 3)
      have hsq : 0 <
          (Real.exp (θ * Real.log 3) - 1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hexp)
      rw [Real.exp_neg]
      field_simp
      nlinarith [hsq, hpos]
    linarith
  calc Real.log 3 / Real.sqrt 3
      = (Real.log 3 / Real.sqrt 3) * 1 := by ring
    _ < (Real.log 3 / Real.sqrt 3) *
          ((Real.exp (θ * Real.log 3) +
            Real.exp (-(θ * Real.log 3))) / 2) :=
        mul_lt_mul_of_pos_left hcosh hcoeff
    _ = (Real.log 3 / Real.sqrt 3) *
          (Real.exp (θ * Real.log 3) +
            Real.exp (-(θ * Real.log 3))) / 2 := by
        ring

end GppPrime3Crossing

end

#print axioms GppPrime3Crossing.weil_prime3_eq
#print axioms GppPrime3Crossing.weil_prime3_nonneg_iff
#print axioms GppPrime3Crossing.prime3_cross_le_peak
#print axioms GppPrime3Crossing.shifted_prime3_coeff_gt
