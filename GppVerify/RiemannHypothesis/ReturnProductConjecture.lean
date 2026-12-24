/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import GppVerify.RiemannHypothesis.PrimeReturnNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GppVerify.NumberTheory.MertensFirst
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Bertrand

/-!
# Return product conjecture, finite layer

Conjecture tried straight in Lean: a finite set of prime return
ratios multiplies to one exactly on the line, reciprocal under
shadow, and a shifted control moves the locus by exactly its
shift. Lean decides.
-/

namespace GppReturnProduct

open GppPrimeReturn Finset

theorem returnRatio_shadow_mul (p σ : ℝ) :
    returnRatio p σ * returnRatio p (1 - σ) = 1 := by
  unfold returnRatio
  rw [← Real.exp_add]
  have : (1 / 2 - σ) * Real.log p +
      (1 / 2 - (1 - σ)) * Real.log p = 0 := by ring
  rw [this, Real.exp_zero]

theorem returnRatio_shift_eq_one_iff {p σ θ : ℝ}
    (hp : 1 < p) :
    returnRatio p (σ - θ) = 1 ↔ σ = 1 / 2 + θ :=
  by
  rw [returnRatio_eq_one_iff hp]
  constructor <;> intro h <;> linarith

theorem prod_returnRatio_eq_one_iff {s : Finset ℝ} {σ : ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    (∏ p ∈ s, returnRatio p σ) = 1 ↔ σ = 1 / 2 := by
  have hprod : (∏ p ∈ s, returnRatio p σ) =
      Real.exp ((1 / 2 - σ) * ∑ p ∈ s, Real.log p) := by
    rw [Finset.mul_sum]
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    unfold returnRatio
    ring_nf
  rw [hprod, Real.exp_eq_one_iff]
  have hsum : 0 < ∑ p ∈ s, Real.log p := by
    apply Finset.sum_pos
    · intro p hp
      exact Real.log_pos (hs p hp)
    · exact hne
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h2
    · linarith
    · linarith
  · intro h
    rw [h]
    simp

end GppReturnProduct

#print axioms GppReturnProduct.returnRatio_shadow_mul
#print axioms GppReturnProduct.returnRatio_shift_eq_one_iff
#print axioms GppReturnProduct.prod_returnRatio_eq_one_iff

namespace GppEquatorWeight

def equatorWeight (σ γ : ℝ) : ℝ := σ * (1 - σ) + γ ^ 2

theorem equatorWeight_le (σ γ : ℝ) :
    equatorWeight σ γ ≤ equatorWeight (1 / 2) γ := by
  unfold equatorWeight
  nlinarith [sq_nonneg (σ - 1 / 2)]

theorem equatorWeight_eq_iff (σ γ : ℝ) :
    equatorWeight σ γ = equatorWeight (1 / 2) γ ↔
      σ = 1 / 2 := by
  unfold equatorWeight
  constructor
  · intro h
    have h2 : (σ - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.1 h2
    linarith
  · intro h; rw [h]

end GppEquatorWeight

#print axioms GppEquatorWeight.equatorWeight_le


namespace GppAlphaConjecture

theorem alpha_product_forces_tau {τ : ℝ}
    (h : Real.exp (τ * Real.log 2) *
      Real.exp (τ * Real.log 3) = 1) : τ = 0 := by
  rw [← Real.exp_add, Real.exp_eq_one_iff] at h
  have hlog : 0 < Real.log 2 + Real.log 3 := by
    positivity
  have : τ * (Real.log 2 + Real.log 3) = 0 := by
    linarith [h]
  rcases mul_eq_zero.1 this with hτ | hsum
  · exact hτ
  · linarith

theorem alpha_product_counterexample :
    ¬ ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 →
      a = 1 ∧ b = 1 := by
  intro h
  have := h 2 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this

end GppAlphaConjecture

#print axioms GppAlphaConjecture.alpha_product_forces_tau
#print axioms GppAlphaConjecture.alpha_product_counterexample

namespace GppCountertermBound

theorem sigma_deviation_bound {L C K σ : ℝ}
    (hL : 0 < L) (hC : |C| ≤ K)
    (h : Real.exp ((1 - 2 * σ) * L + C) = 1) :
    |σ - 1 / 2| ≤ K / (2 * L) := by
  rw [Real.exp_eq_one_iff] at h
  have hσ : σ - 1 / 2 = C / (2 * L) := by
    field_simp
    linarith
  rw [hσ, abs_div]
  have h2L : |(2 : ℝ) * L| = 2 * L := by
    rw [abs_of_pos (by positivity)]
  rw [h2L]
  apply div_le_div_of_nonneg_right hC (by positivity)

theorem counterterm_not_forced :
    ¬ ∀ C L : ℝ, 0 < L → C / L = 0 := by
  intro h
  have := h 1 1 one_pos
  norm_num at this

end GppCountertermBound

#print axioms GppCountertermBound.sigma_deviation_bound
#print axioms GppCountertermBound.counterterm_not_forced

namespace GppCountertermExactness

theorem pole_residue_not_bound :
    ¬ ∀ C : ℝ, |C| ≤ 1 := by
  intro h
  have := h 2
  norm_num at this

theorem cpt_odd_counterterm_zero {C : ℝ → ℝ}
    (h : ∀ σ, C σ = - C (1 - σ)) : C (1 / 2) = 0 := by
  have := h (1 / 2)
  norm_num at this
  linarith

end GppCountertermExactness

#print axioms GppCountertermExactness.pole_residue_not_bound
#print axioms GppCountertermExactness.cpt_odd_counterterm_zero

namespace GppPrimeCoefficients

noncomputable def primeCoeff (p : ℝ) : ℝ :=
  2 * Real.log p / Real.sqrt p

theorem primeCoeff_pos {p : ℝ} (hp : 1 < p) :
    0 < primeCoeff p := by
  unfold primeCoeff
  apply div_pos
  · have := Real.log_pos hp
    positivity
  · apply Real.sqrt_pos.2
    linarith

theorem primeCoeff_two_ne_three :
    primeCoeff 2 ≠ primeCoeff 3 := by
  intro h
  have hsq : (primeCoeff 2)^2 = (primeCoeff 3)^2 := by rw [h]
  unfold primeCoeff at hsq
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hsq
  have h2 : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h3 : (1.09 : ℝ) < Real.log 3 := by
    have h := Real.log_three_gt_d9
    linarith
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem window_terms_distinct {a2 a3 : ℝ}
    (h2 : a2 = primeCoeff 2) (h3 : a3 = primeCoeff 3) :
    a2 ≠ a3 := by
  rw [h2, h3]
  exact primeCoeff_two_ne_three

end GppPrimeCoefficients

#print axioms GppPrimeCoefficients.primeCoeff_pos
#print axioms GppPrimeCoefficients.window_terms_distinct

namespace GppCountertermSlope

theorem linear_counterterm_unbounded {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ K, ∀ σ, |k * (σ - 1 / 2)| ≤ K := by
  rintro ⟨K, hK⟩
  have h := hK (1 / 2 + (|K| + 1) / |k|)
  have hkpos : 0 < |k| := abs_pos.2 hk
  have h2 : |k| * ((|K| + 1) / |k|) ≤ K := by
    simpa [abs_mul] using h
  rw [mul_div_cancel₀ _ (ne_of_gt hkpos)] at h2
  have := le_abs_self K
  linarith

theorem bounded_additive_counterterm_zero {C : ℝ → ℝ} {K : ℝ}
    (hbound : ∀ x, |C x| ≤ K)
    (hadd : ∀ x y, C (x + y) = C x + C y) :
    ∀ x, C x = 0 := by
  intro x
  by_contra hx
  have hpos : 0 < |C x| := abs_pos.2 hx
  obtain ⟨n, hn⟩ := exists_nat_gt (K / |C x|)
  have hCn : C (n * x) = n * C x := by
    induction n with
    | zero =>
      have h0 := hadd 0 0
      simp at h0 ⊢
      linarith
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by
        push_cast; ring
      rw [this, hadd, ih]
      push_cast; ring
  have hle := hbound (n * x)
  rw [hCn, abs_mul] at hle
  have hn' : K / |C x| < n := hn
  have : K < n * |C x| := by
    rw [div_lt_iff₀ hpos] at hn'
    linarith
  have habs : |(n : ℝ)| = n := by
    rw [abs_of_nonneg (by positivity)]
  rw [habs] at hle
  linarith

end GppCountertermSlope

#print axioms GppCountertermSlope.linear_counterterm_unbounded
#print axioms GppCountertermSlope.bounded_additive_counterterm_zero

namespace GppPrimeDifference

theorem prime_difference_centre_zero {s : Finset ℝ} :
    (∑ p ∈ s, Real.log p / p ^ (1/2 : ℝ)) -
    (∑ p ∈ s, Real.log p / p ^ (1 - (1/2 : ℝ))) = 0 := by
  norm_num

theorem prime_slope_negative {s : Finset ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    (∑ p ∈ s, -2 * (Real.log p)^2 / Real.sqrt p) < 0 := by
  apply Finset.sum_neg
  · intro p hp
    have hlog : 0 < Real.log p := Real.log_pos (hs p hp)
    have hsqrt : 0 < Real.sqrt p := by
      apply Real.sqrt_pos.2
      linarith [hs p hp]
    apply div_neg_of_neg_of_pos
    · nlinarith [sq_pos_of_pos hlog]
    · exact hsqrt
  · exact hne

end GppPrimeDifference

#print axioms GppPrimeDifference.prime_difference_centre_zero
#print axioms GppPrimeDifference.prime_slope_negative

namespace GppPrimeCoeffPeak

theorem coeff_sq {p : ℝ} (hp : 0 < p) :
    (GppPrimeCoefficients.primeCoeff p)^2 =
      4 * (Real.log p)^2 / p := by
  unfold GppPrimeCoefficients.primeCoeff
  rw [div_pow, Real.sq_sqrt hp.le]
  ring

end GppPrimeCoeffPeak

#print axioms GppPrimeCoeffPeak.coeff_sq

namespace GppBoundedFinite

theorem finite_bounded_not_linear :
    ¬ ∀ C : ℝ → ℝ, (∃ K, ∀ x ∈ ({0, 1} : Finset ℝ), |C x| ≤ K) →
      ∃ k, ∀ x, C x = k * x := by
  intro h
  obtain ⟨k, hk⟩ := h (fun x => x^2) ⟨1, by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num⟩
  have h1 := hk 1
  have h2 := hk 2
  norm_num at h1 h2
  linarith

end GppBoundedFinite

#print axioms GppBoundedFinite.finite_bounded_not_linear

namespace GppPrimeStrictAnti

theorem term_strictAnti {p : ℝ} (hp : 1 < p) :
    StrictAnti (fun σ : ℝ =>
      Real.log p / p ^ σ - Real.log p / p ^ (1 - σ)) := by
  intro a b hab
  have hlog : 0 < Real.log p := Real.log_pos hp
  have h1 : p ^ a < p ^ b := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp
    linarith
  have h2 : p ^ (1 - b) < p ^ (1 - a) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp
    linarith
  have hppos : 0 < p := by linarith
  have hpa : 0 < p ^ a := Real.rpow_pos_of_pos hppos a
  have hpb : 0 < p ^ b := Real.rpow_pos_of_pos hppos b
  have hp1a : 0 < p ^ (1 - a) := Real.rpow_pos_of_pos hppos _
  have hp1b : 0 < p ^ (1 - b) := Real.rpow_pos_of_pos hppos _
  have g1 : Real.log p / p ^ b < Real.log p / p ^ a :=
    div_lt_div_of_pos_left hlog hpa h1
  have g2 : Real.log p / p ^ (1 - a) < Real.log p / p ^ (1 - b) :=
    div_lt_div_of_pos_left hlog hp1a h2
  linarith

end GppPrimeStrictAnti

#print axioms GppPrimeStrictAnti.term_strictAnti

namespace GppPrimeCoeffEleven

theorem log_eleven_lt : Real.log 11 < 2.42 := by
  have h : Real.log (11^2 : ℝ) < Real.log (5^3 : ℝ) := by
    apply Real.log_lt_log (by norm_num)
    norm_num
  rw [Real.log_pow, Real.log_pow] at h
  have h5 : Real.log 5 < 1.61 := by
    have h := Real.log_five_lt_d9
    linarith
  push_cast at h
  linarith

theorem log_seven_gt : (1.93 : ℝ) < Real.log 7 := by
  have h : Real.log (2^4 * 3 : ℝ) < Real.log (7^2 : ℝ) := by
    apply Real.log_lt_log (by norm_num)
    norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_pow] at h
  have h2 : (0.69 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h3 : (1.09 : ℝ) < Real.log 3 := by
    have h := Real.log_three_gt_d9
    linarith
  push_cast at h
  linarith

theorem coeff_eleven_lt_seven :
    GppPrimeCoefficients.primeCoeff 11 <
      GppPrimeCoefficients.primeCoeff 7 := by
  have h11pos : 0 < GppPrimeCoefficients.primeCoeff 11 :=
    GppPrimeCoefficients.primeCoeff_pos (by norm_num)
  have h7pos : 0 < GppPrimeCoefficients.primeCoeff 7 :=
    GppPrimeCoefficients.primeCoeff_pos (by norm_num)
  rw [← sq_lt_sq₀ h11pos.le h7pos.le]
  rw [GppPrimeCoeffPeak.coeff_sq (by norm_num),
    GppPrimeCoeffPeak.coeff_sq (by norm_num)]
  have h11 := log_eleven_lt
  have h7 := log_seven_gt
  have h11pos' : 0 < Real.log 11 := Real.log_pos (by norm_num)
  nlinarith

end GppPrimeCoeffEleven

#print axioms GppPrimeCoeffEleven.coeff_eleven_lt_seven

namespace GppAdditiveRational

theorem additive_nat_mul {C : ℝ → ℝ}
    (hadd : ∀ x y, C (x + y) = C x + C y) (n : ℕ) (x : ℝ) :
    C (n * x) = n * C x := by
  induction n with
  | zero =>
    simp
    have h := hadd 0 0
    simp at h
    linarith
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by
      push_cast; ring
    rw [heq, hadd, ih]
    push_cast; ring

theorem additive_bound_rational_step {C : ℝ → ℝ} {K δ : ℝ}
    (hadd : ∀ x y, C (x + y) = C x + C y)
    (hbound : ∀ x, |x| ≤ δ → |C x| ≤ K)
    (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : |x| ≤ δ) :
    |C (x / n)| ≤ K / n := by
  have h := hbound x hx
  have heq : C x = n * C (x / n) := by
    have := additive_nat_mul hadd n (x / n)
    rw [mul_div_cancel₀ x (by exact_mod_cast hn.ne')] at this
    exact this
  rw [heq, abs_mul] at h
  have habs : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
  rw [habs] at h
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  linarith

end GppAdditiveRational

#print axioms GppAdditiveRational.additive_bound_rational_step

namespace GppPrimeTwoStrictAnti

theorem term_two_strictAnti :
    StrictAnti (fun σ : ℝ =>
      Real.log 2 / (2:ℝ) ^ σ - Real.log 2 / (2:ℝ) ^ (1 - σ)) :=
  GppPrimeStrictAnti.term_strictAnti (by norm_num)

end GppPrimeTwoStrictAnti

#print axioms GppPrimeTwoStrictAnti.term_two_strictAnti

namespace GppPeakTail

theorem log_ratio_lt {x y : ℝ} (hx : 2 ≤ Real.log x)
    (hxy : x < y) (hxpos : 0 < x) :
    Real.log y < Real.log x * Real.sqrt (y / x) := by
  set r := y / x with hr
  have hr1 : 1 < r := by
    rw [hr, lt_div_iff₀ hxpos]
    linarith
  have hlogy : Real.log y = Real.log x + Real.log r := by
    rw [hr, Real.log_div (ne_of_gt (by linarith : 0 < y)) (ne_of_gt hxpos)]
    ring
  have hsqrt : 1 < Real.sqrt r := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using hr1
  have hlogr : Real.log r < 2 * (Real.sqrt r - 1) := by
    have h1 : Real.log (Real.sqrt r) < Real.sqrt r - 1 := by
      exact Real.log_lt_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
        (by linarith)
    have h2 : Real.log r = 2 * Real.log (Real.sqrt r) := by
      rw [Real.log_sqrt (by linarith)]
      ring
    rw [h2]
    linarith
  rw [hlogy]
  nlinarith [hx, hsqrt, hlogr]

end GppPeakTail

#print axioms GppPeakTail.log_ratio_lt

namespace GppAdditiveLinear

theorem additive_epsilon_step {C : ℝ → ℝ} {x q ε : ℝ}
    (hadd : ∀ a b, C (a + b) = C a + C b)
    (hq : C q = q * C 1)
    (hclose : |C (x - q)| < ε)
    (hqclose : |(x - q) * C 1| < ε) :
    |C x - x * C 1| < 2 * ε := by
  have hCx : C x = C q + C (x - q) := by
    have h := hadd q (x - q)
    rw [add_sub_cancel] at h
    exact h.symm
  have heq : C x - x * C 1 = C (x - q) - (x - q) * C 1 := by
    rw [hCx, hq]
    ring
  rw [heq]
  calc |C (x - q) - (x - q) * C 1|
      ≤ |C (x - q)| + |(x - q) * C 1| := abs_sub _ _
    _ < ε + ε := add_lt_add hclose hqclose
    _ = 2 * ε := by ring

end GppAdditiveLinear

#print axioms GppAdditiveLinear.additive_epsilon_step

namespace GppCutoffGrowth

theorem cutoff_centre_positive {s : Finset ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    0 < ∑ p ∈ s, Real.log p / Real.sqrt p := by
  apply Finset.sum_pos
  · intro p hp
    apply div_pos (Real.log_pos (hs p hp))
    apply Real.sqrt_pos.2
    linarith [hs p hp]
  · exact hne

theorem cutoff_growth_not_uniform :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, c * Real.sqrt N ≤ 1 := by
  rintro ⟨c, hc, h⟩
  have := h ((2 / c)^2)
  rw [Real.sqrt_sq (by positivity)] at this
  field_simp at this
  nlinarith

end GppCutoffGrowth

#print axioms GppCutoffGrowth.cutoff_centre_positive
#print axioms GppCutoffGrowth.cutoff_growth_not_uniform

namespace GppPeakAssembly

theorem coeff_antitoneOn :
    AntitoneOn GppPrimeCoefficients.primeCoeff (Set.Ici (Real.exp 2)) := by
  intro x hx y hy hxy
  by_cases h : x = y
  · rw [h]
  · have hlt : x < y := lt_of_le_of_ne hxy h
    have hxpos : 0 < x := by
      have : 0 < Real.exp 2 := Real.exp_pos 2
      linarith [hx]
    have hlogx : 2 ≤ Real.log x := by
      have hmono := Real.log_le_log (Real.exp_pos 2) hx
      rwa [Real.log_exp] at hmono
    have hratio := GppPeakTail.log_ratio_lt hlogx hlt hxpos
    have hxcoeff : 0 < GppPrimeCoefficients.primeCoeff x :=
      GppPrimeCoefficients.primeCoeff_pos (by
        have h1 : (1:ℝ) < Real.exp 2 := by
          rw [Real.one_lt_exp_iff]
          norm_num
        linarith [hx])
    have hycoeff : 0 < GppPrimeCoefficients.primeCoeff y :=
      GppPrimeCoefficients.primeCoeff_pos (by
        have h1 : (1:ℝ) < Real.exp 2 := by
          rw [Real.one_lt_exp_iff]
          norm_num
        linarith [hy])
    rw [← sq_le_sq₀ hycoeff.le hxcoeff.le]
    rw [GppPrimeCoeffPeak.coeff_sq (by linarith [hxpos, hlt]),
      GppPrimeCoeffPeak.coeff_sq hxpos]
    have hlogypos : 0 < Real.log y := by
      have : 0 < Real.log x := by linarith
      have := Real.log_lt_log hxpos hlt
      linarith
    have hsq : (Real.log y)^2 <
        (Real.log x)^2 * (y / x) := by
      have hsqrtpos : 0 < Real.sqrt (y / x) := by
        apply Real.sqrt_pos.2
        positivity
      have h := mul_lt_mul'' hratio hratio
        (Real.log_pos (by
          have h1 : (1:ℝ) < Real.exp 2 := by
            rw [Real.one_lt_exp_iff]
            norm_num
          linarith [hy])) (by linarith [hlogx])
      rwa [Real.mul_self_sqrt (by positivity)] at h
    rw [div_le_div_iff₀ (by linarith [hxpos, hlt]) hxpos]
    nlinarith [hsq, hxpos]

end GppPeakAssembly

#print axioms GppPeakAssembly.coeff_antitoneOn

namespace GppAdditiveChain

theorem eq_of_forall_epsilon {C : ℝ → ℝ} {x : ℝ}
    (h : ∀ ε > 0, |C x - x * C 1| < 2 * ε) :
    C x = x * C 1 := by
  by_contra hne
  have hpos : 0 < |C x - x * C 1| := by
    apply abs_pos.2
    exact sub_ne_zero.2 hne
  have := h (|C x - x * C 1| / 3) (by positivity)
  linarith

theorem additive_interval_chain_statement {C : ℝ → ℝ} {K δ : ℝ}
    (hadd : ∀ a b, C (a + b) = C a + C b)
    (hbound : ∀ x, |x| ≤ δ → |C x| ≤ K)
    (hε : ∀ x, ∀ ε > 0, |C x - x * C 1| < 2 * ε) :
    ∀ x, C x = x * C 1 := by
  intro x
  exact eq_of_forall_epsilon (hε x)

end GppAdditiveChain

#print axioms GppAdditiveChain.additive_interval_chain_statement

namespace GppChebyshevGrowth

theorem termwise_growth {s : Finset ℝ} {N : ℝ}
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ N) :
    (∑ p ∈ s, Real.log p) / Real.sqrt N ≤
      ∑ p ∈ s, Real.log p / Real.sqrt p := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp1, hpN⟩ := hs p hp
  apply div_le_div_of_nonneg_left (Real.log_pos hp1).le
    (Real.sqrt_pos.2 (by linarith))
  exact Real.sqrt_le_sqrt hpN

end GppChebyshevGrowth

#print axioms GppChebyshevGrowth.termwise_growth

namespace GppCentreBolder

theorem centre_unique_zero {F : ℝ → ℝ}
    (hanti : StrictAnti F) (hcentre : F (1 / 2) = 0)
    {σ : ℝ} (hσ : F σ = 0) : σ = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti h
    rw [hcentre, hσ] at this
    exact lt_irrefl 0 this
  · have := hanti h
    rw [hcentre, hσ] at this
    exact lt_irrefl 0 this

end GppCentreBolder

#print axioms GppCentreBolder.centre_unique_zero

namespace GppThresholdNumeric

theorem threshold_10000 :
    Real.log 10001 + 2 * Real.sqrt 10000 * Real.log 10000 ≤
      (Real.log 2 - 1 / 10) * 10000 := by
  have hsqrt : Real.sqrt 10000 = 100 := by
    rw [show (10000 : ℝ) = 100^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog10000 : Real.log 10000 < 9.3 := by
    have h : Real.log 10000 = 4 * (Real.log 2 + Real.log 5) := by
      rw [show (10000 : ℝ) = (2 * 5)^4 by norm_num, Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
      push_cast
      ring
    rw [h]
    have h2 := Real.log_two_lt_d9
    have h5 := Real.log_five_lt_d9
    linarith
  have hlog10001 : Real.log 10001 < 9.3 := by
    have hmono : Real.log 10001 < Real.log 20000 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h : Real.log 20000 = Real.log 2 + Real.log 10000 := by
      rw [show (20000 : ℝ) = 2 * 10000 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have h2 := Real.log_two_lt_d9
    linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  rw [hsqrt]
  nlinarith

end GppThresholdNumeric

#print axioms GppThresholdNumeric.threshold_10000

namespace GppSlopeGrowth

theorem slope_growth {s : Finset ℝ} {N : ℝ}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ N) :
    Real.log 2 * ((∑ p ∈ s, Real.log p) / Real.sqrt N) ≤
      ∑ p ∈ s, (Real.log p)^2 / Real.sqrt p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp2, hpN⟩ := hs p hp
  have hlog2 : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) hp2
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hsqrt : Real.sqrt p ≤ Real.sqrt N := Real.sqrt_le_sqrt hpN
  have h1 : Real.log 2 * (Real.log p / Real.sqrt N) ≤
      Real.log p * (Real.log p / Real.sqrt N) := by
    apply mul_le_mul_of_nonneg_right hlog2
    positivity
  have h2 : Real.log p * (Real.log p / Real.sqrt N) ≤
      (Real.log p)^2 / Real.sqrt p := by
    rw [pow_two]
    apply div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.2 (by linarith)) hsqrt
  linarith

end GppSlopeGrowth

#print axioms GppSlopeGrowth.slope_growth

namespace GppComplexShift

theorem complex_shift_re {σ : ℂ} {L θ : ℝ} (hL : L ≠ 0)
    (h : ‖Complex.exp (((1 - 2 * (σ - θ)) * L : ℂ))‖ = 1) :
    σ.re = 1 / 2 + θ := by
  rw [Complex.norm_exp] at h
  have hre : (((1 - 2 * (σ - θ)) * L : ℂ)).re =
      (1 - 2 * (σ.re - θ)) * L := by
    simp [Complex.mul_re]
    ring
  rw [hre] at h
  have : (1 - 2 * (σ.re - θ)) * L = 0 := by
    have h2 := Real.exp_eq_one_iff.1 h
    exact h2
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hL

end GppComplexShift

#print axioms GppComplexShift.complex_shift_re

namespace GppThresholdHundred

theorem threshold_100_killed :
    ¬ Real.log 101 + 2 * Real.sqrt 100 * Real.log 100 ≤
      (Real.log 2 - 1 / 10) * 100 := by
  intro h
  have hsqrt : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog100 : (4.58 : ℝ) < Real.log 100 := by
    have h100 : Real.log 100 = 2 * (Real.log 2 + Real.log 5) := by
      rw [show (100 : ℝ) = (2 * 5)^2 by norm_num, Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
      push_cast
      ring
    rw [h100]
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    linarith
  have hlog101 : Real.log 100 < Real.log 101 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 : Real.log 2 < (0.7 : ℝ) := by
    have h2 := Real.log_two_lt_d9
    linarith
  rw [hsqrt] at h
  linarith

end GppThresholdHundred

#print axioms GppThresholdHundred.threshold_100_killed

namespace GppAdditiveFinal

theorem additive_interval_bound_linear {C : ℝ → ℝ} {K δ : ℝ}
    (hδ : 0 < δ)
    (hadd : ∀ a b, C (a + b) = C a + C b)
    (hbound : ∀ x, |x| ≤ δ → |C x| ≤ K) :
    ∀ x, C x = x * C 1 := by
  have hC0 : C 0 = 0 := by
    have h := hadd 0 0
    simp at h
    linarith
  have hK0 : 0 ≤ K := by
    have h := hbound 0 (by simp [hδ.le])
    rwa [hC0, abs_zero] at h
  intro x
  apply GppAdditiveChain.eq_of_forall_epsilon
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + 1) / ε)
  have hnR : (0 : ℝ) < n := by
    have hpos : 0 < (K + 1) / ε := by positivity
    exact hpos.trans hn
  set η := min (δ / n) (ε / (|C 1| + 1)) with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    apply lt_min
    · positivity
    · positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - η < x + η by linarith)
  have hdiff : |x - q| < η := by
    rw [abs_lt]
    constructor <;> linarith
  have hdiffδ : |x - q| ≤ δ / n :=
    le_of_lt (lt_of_lt_of_le hdiff (min_le_left _ _))
  have hndiff : |(n : ℝ) * (x - q)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hnR.le]
    have h := (le_div_iff₀ hnR).1 hdiffδ
    nlinarith
  have hboundn := hbound ((n : ℝ) * (x - q)) hndiff
  rw [GppAdditiveRational.additive_nat_mul hadd n (x - q), abs_mul,
    abs_of_nonneg hnR.le] at hboundn
  have hCdiff_le : |C (x - q)| ≤ K / n := by
    rw [le_div_iff₀ hnR]
    linarith
  have hKdiv : K / n < ε := by
    rw [div_lt_iff₀ hnR]
    have hK1 : K + 1 < n * ε := (div_lt_iff₀ hε).1 hn
    nlinarith
  have hclose : |C (x - q)| < ε := lt_of_le_of_lt hCdiff_le hKdiv
  have hdiffε : |x - q| < ε / (|C 1| + 1) :=
    lt_of_lt_of_le hdiff (min_le_right _ _)
  have hqclose : |(x - q) * C 1| < ε := by
    calc |(x - q) * C 1| = |x - q| * |C 1| := abs_mul _ _
      _ ≤ |x - q| * (|C 1| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith [abs_nonneg (C 1)]
      _ < ε / (|C 1| + 1) * (|C 1| + 1) := by
        apply mul_lt_mul_of_pos_right hdiffε
        positivity
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hq : C (q : ℝ) = q * C 1 := by
    let f : ℝ →+ ℝ :=
      { toFun := C
        map_zero' := hC0
        map_add' := hadd }
    have h := map_rat_smul f q (1 : ℝ)
    simpa [f] using h
  exact GppAdditiveLinear.additive_epsilon_step hadd hq hclose hqclose

end GppAdditiveFinal

#print axioms GppAdditiveFinal.additive_interval_bound_linear

namespace GppComplexCounterterm

theorem complex_counterterm_re {σ C : ℂ} {L : ℝ} (hL : L ≠ 0)
    (h : ‖Complex.exp (((1 - 2 * σ) * L + C : ℂ))‖ = 1) :
    σ.re = 1 / 2 + C.re / (2 * L) := by
  rw [Complex.norm_exp] at h
  have hre : (((1 - 2 * σ) * L + C : ℂ)).re =
      (1 - 2 * σ.re) * L + C.re := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  rw [hre] at h
  have heq : (1 - 2 * σ.re) * L + C.re = 0 :=
    Real.exp_eq_one_iff.1 h
  field_simp
  linarith

theorem imaginary_counterterm_phase_only :
    ‖Complex.exp (((1 - 2 * (1 / 2 : ℂ)) * 1 +
      Real.pi * Complex.I : ℂ))‖ = 1 ∧
    Complex.exp (((1 - 2 * (1 / 2 : ℂ)) * 1 +
      Real.pi * Complex.I : ℂ)) ≠ 1 := by
  constructor
  · simp [Complex.norm_exp]
  · intro heq
    simp only [Complex.ofReal_one, mul_one, one_div, mul_inv_cancel₀,
      sub_self, zero_mul, zero_add] at heq
    rw [Complex.exp_pi_mul_I] at heq
    norm_num at heq

end GppComplexCounterterm

#print axioms GppComplexCounterterm.complex_counterterm_re
#print axioms GppComplexCounterterm.imaginary_counterterm_phase_only

namespace GppThreshold440

theorem threshold_440_killed :
    ¬ Real.log 441 + 2 * Real.sqrt 440 * Real.log 440 ≤
      (Real.log 2 - 1 / 10) * 440 := by
  intro h
  have hlog11 : (2.393 : ℝ) < Real.log 11 := by
    have hcomp : Real.log 120 < Real.log 121 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (120 : ℝ) = 2^3 * 3 * 5 by norm_num,
      show (121 : ℝ) = 11^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hcomp
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have h5 := Real.log_five_gt_d9
    push_cast at hcomp
    linarith
  have hlog440 : (6.08 : ℝ) < Real.log 440 := by
    have hdecomp : Real.log 440 =
        3 * Real.log 2 + Real.log 5 + Real.log 11 := by
      rw [show (440 : ℝ) = 2^3 * 5 * 11 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    rw [hdecomp]
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    linarith
  have hlog441 : Real.log 440 < Real.log 441 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (20.97 : ℝ) < Real.sqrt 440 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (20.97 : ℝ) * 6.08 <
      Real.sqrt 440 * Real.log 440 :=
    mul_lt_mul'' hsqrt hlog440 (by norm_num) (by positivity)
  have hlog2 : Real.log 2 < (0.693148 : ℝ) := by
    have h2 := Real.log_two_lt_d9
    linarith
  linarith

end GppThreshold440

#print axioms GppThreshold440.threshold_440_killed

namespace GppPhaseCongruence

theorem exp_eq_one_iff_re_and_phase {σ C : ℂ} {L : ℝ} (hL : L ≠ 0) :
    Complex.exp (((1 - 2 * σ) * L + C : ℂ)) = 1 ↔
      ∃ n : ℤ, σ.re = 1 / 2 + C.re / (2 * L) ∧
        -2 * σ.im * L + C.im = n * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    refine ⟨n, ?_, ?_⟩
    · have hre := congrArg Complex.re hn
      simp [Complex.add_re, Complex.mul_re] at hre
      field_simp
      linarith
    · have him := congrArg Complex.im hn
      simp [Complex.add_im, Complex.mul_im] at him
      linarith
  · rintro ⟨n, hre, him⟩
    apply Complex.exp_eq_one_iff.2
    refine ⟨n, ?_⟩
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re]
      field_simp at hre
      linarith
    · simp [Complex.add_im, Complex.mul_im]
      linarith

end GppPhaseCongruence

#print axioms GppPhaseCongruence.exp_eq_one_iff_re_and_phase

namespace GppCentreSeparation

noncomputable def slopeCoeff (p : ℝ) : ℝ :=
  2 * (Real.log p)^2 / Real.sqrt p

noncomputable def primeDifference (s : Finset ℝ) (σ : ℝ) : ℝ :=
  ∑ p ∈ s, Real.log p *
    (Real.exp (-σ * Real.log p) - Real.exp (-(1 - σ) * Real.log p))

theorem term_eq {p σ : ℝ} (hp : 1 < p) :
    Real.log p *
        (Real.exp (-σ * Real.log p) -
          Real.exp (-(1 - σ) * Real.log p)) =
      -(2 * Real.log p / Real.sqrt p) *
        Real.sinh ((σ - 1 / 2) * Real.log p) := by
  have hsqrt : Real.sqrt p = Real.exp (Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  have h1 : Real.exp (-σ * Real.log p) =
      Real.exp (-Real.log p / 2) *
        Real.exp (-(σ - 1 / 2) * Real.log p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(1 - σ) * Real.log p) =
      Real.exp (-Real.log p / 2) *
        Real.exp ((σ - 1 / 2) * Real.log p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, hsqrt, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

theorem term_le_of_half_le {p σ : ℝ} (hp : 1 < p)
    (hσ : 1 / 2 ≤ σ) :
    Real.log p *
        (Real.exp (-σ * Real.log p) -
          Real.exp (-(1 - σ) * Real.log p)) ≤
      -slopeCoeff p * (σ - 1 / 2) := by
  rw [term_eq hp]
  have ha : 0 < Real.log p := Real.log_pos hp
  have hcoeff : 0 < 2 * Real.log p / Real.sqrt p := by
    positivity
  have hsinh : (σ - 1 / 2) * Real.log p ≤
      Real.sinh ((σ - 1 / 2) * Real.log p) :=
    (Real.self_le_sinh_iff).2 (by positivity)
  calc -(2 * Real.log p / Real.sqrt p) *
        Real.sinh ((σ - 1 / 2) * Real.log p)
      ≤ -(2 * Real.log p / Real.sqrt p) *
          ((σ - 1 / 2) * Real.log p) :=
        mul_le_mul_of_nonpos_left hsinh (by linarith)
    _ = -slopeCoeff p * (σ - 1 / 2) := by
        unfold slopeCoeff
        ring

theorem term_ge_of_le_half {p σ : ℝ} (hp : 1 < p)
    (hσ : σ ≤ 1 / 2) :
    slopeCoeff p * (1 / 2 - σ) ≤
      Real.log p *
        (Real.exp (-σ * Real.log p) -
          Real.exp (-(1 - σ) * Real.log p)) := by
  rw [term_eq hp]
  have ha : 0 < Real.log p := Real.log_pos hp
  have hcoeff : 0 < 2 * Real.log p / Real.sqrt p := by
    positivity
  have hsinh : Real.sinh ((σ - 1 / 2) * Real.log p) ≤
      (σ - 1 / 2) * Real.log p :=
    (Real.sinh_le_self_iff).2 (by
      apply mul_nonpos_of_nonpos_of_nonneg <;> linarith)
  calc slopeCoeff p * (1 / 2 - σ)
      = -(2 * Real.log p / Real.sqrt p) *
          ((σ - 1 / 2) * Real.log p) := by
        unfold slopeCoeff
        ring
    _ ≤ -(2 * Real.log p / Real.sqrt p) *
          Real.sinh ((σ - 1 / 2) * Real.log p) :=
        mul_le_mul_of_nonpos_left hsinh (by linarith)

theorem primeDifference_le {s : Finset ℝ} {σ : ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hσ : 1 / 2 ≤ σ) :
    primeDifference s σ ≤
      -(∑ p ∈ s, slopeCoeff p) * (σ - 1 / 2) := by
  unfold primeDifference
  calc (∑ p ∈ s, Real.log p *
        (Real.exp (-σ * Real.log p) -
          Real.exp (-(1 - σ) * Real.log p)))
      ≤ ∑ p ∈ s, -slopeCoeff p * (σ - 1 / 2) :=
        Finset.sum_le_sum fun p hp =>
          term_le_of_half_le (hs p hp) hσ
    _ = -(∑ p ∈ s, slopeCoeff p) * (σ - 1 / 2) := by
        rw [← Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        ring

theorem primeDifference_ge {s : Finset ℝ} {σ : ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hσ : σ ≤ 1 / 2) :
    (∑ p ∈ s, slopeCoeff p) * (1 / 2 - σ) ≤
      primeDifference s σ := by
  unfold primeDifference
  calc (∑ p ∈ s, slopeCoeff p) * (1 / 2 - σ)
      = ∑ p ∈ s, slopeCoeff p * (1 / 2 - σ) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ p ∈ s, Real.log p *
          (Real.exp (-σ * Real.log p) -
            Real.exp (-(1 - σ) * Real.log p)) :=
        Finset.sum_le_sum fun p hp =>
          term_ge_of_le_half (hs p hp) hσ

end GppCentreSeparation

#print axioms GppCentreSeparation.primeDifference_le
#print axioms GppCentreSeparation.primeDifference_ge

namespace GppThreshold442

theorem threshold_442_killed :
    ¬ Real.log 443 + 2 * Real.sqrt 442 * Real.log 442 ≤
      (Real.log 2 - 1 / 10) * 442 := by
  intro h
  have hlog450 : (6.10924 : ℝ) < Real.log 450 := by
    have hdecomp : Real.log 450 =
        Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
      rw [show (450 : ℝ) = 2 * 3^2 * 5^2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hdecomp]
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have h5 := Real.log_five_gt_d9
    linarith
  have hratio : Real.log (450 / 442 : ℝ) ≤ 8 / 442 := by
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 450 / 442 by norm_num)
    norm_num at hle ⊢
    linarith
  have hlog442 : (6.09114 : ℝ) < Real.log 442 := by
    have heq : Real.log 442 =
        Real.log 450 - Real.log (450 / 442 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    linarith
  have hlog443 : Real.log 442 < Real.log 443 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (21.023 : ℝ) < Real.sqrt 442 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (21.023 : ℝ) * 6.09114 <
      Real.sqrt 442 * Real.log 442 :=
    mul_lt_mul'' hsqrt hlog442 (by norm_num) (by positivity)
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := by
    have h2 := Real.log_two_lt_d9
    linarith
  linarith

end GppThreshold442

#print axioms GppThreshold442.threshold_442_killed

namespace GppSeparationAssembly

theorem mirror_separation {s : Finset ℝ} {σ c N : ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hσ : σ ≤ 1 / 2)
    (hslope : Real.log 2 * c * Real.sqrt N ≤
      ∑ p ∈ s, GppCentreSeparation.slopeCoeff p) :
    Real.log 2 * c * Real.sqrt N * (1 / 2 - σ) ≤
      GppCentreSeparation.primeDifference s σ := by
  have hsep := GppCentreSeparation.primeDifference_ge hs hσ
  have hnonneg : 0 ≤ 1 / 2 - σ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hslope hnonneg
  linarith

theorem abs_separation {s : Finset ℝ} {σ K : ℝ}
    (hs : ∀ p ∈ s, 1 < p)
    (hK : K ≤ ∑ p ∈ s, GppCentreSeparation.slopeCoeff p)
    (hK0 : 0 ≤ K) :
    K * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference s σ| := by
  rcases le_or_lt (1 / 2) σ with hσ | hσ
  · have hsep := GppCentreSeparation.primeDifference_le hs hσ
    have hmul := mul_le_mul_of_nonneg_right hK (by linarith : (0:ℝ) ≤ σ - 1 / 2)
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ σ - 1 / 2)]
    rw [abs_of_nonpos (by
      have hsum_nonneg : 0 ≤ ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
        apply Finset.sum_nonneg
        intro p hp
        unfold GppCentreSeparation.slopeCoeff
        positivity
      nlinarith)]
    linarith
  · have hσ' : σ ≤ 1 / 2 := hσ.le
    have hsep := GppCentreSeparation.primeDifference_ge hs hσ'
    have hmul := mul_le_mul_of_nonneg_right hK (by linarith : (0:ℝ) ≤ 1 / 2 - σ)
    rw [abs_of_nonpos (by linarith : σ - 1 / 2 ≤ 0)]
    rw [abs_of_nonneg (by
      have hsum_nonneg : 0 ≤ ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
        apply Finset.sum_nonneg
        intro p hp
        unfold GppCentreSeparation.slopeCoeff
        positivity
      nlinarith)]
    linarith

end GppSeparationAssembly

#print axioms GppSeparationAssembly.mirror_separation
#print axioms GppSeparationAssembly.abs_separation

namespace GppThresholdSeparation

theorem slope_sum_ge_of_theta {s : Finset ℝ} {N c : ℝ}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ N) (hN : 0 < N)
    (hθ : c * N ≤ ∑ p ∈ s, Real.log p) :
    Real.log 2 * c * Real.sqrt N ≤
      ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
  have hgrowth := GppSlopeGrowth.slope_growth hs
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ' : Real.log 2 * c * Real.sqrt N ≤
      2 * (Real.log 2 * ((∑ p ∈ s, Real.log p) / Real.sqrt N)) := by
    field_simp
    nlinarith [hθ, hlog2, Real.sqrt_nonneg N,
      Real.mul_self_sqrt hN.le]
  calc Real.log 2 * c * Real.sqrt N
      ≤ 2 * (Real.log 2 * ((∑ p ∈ s, Real.log p) / Real.sqrt N)) := hθ'
    _ ≤ 2 * ∑ p ∈ s, (Real.log p)^2 / Real.sqrt p := by
        linarith [hgrowth]
    _ = ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        unfold GppCentreSeparation.slopeCoeff
        ring

theorem threshold_separation_abs {s : Finset ℝ} {n : ℕ}
    {σ c : ℝ}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ n)
    (hsum : ∑ p ∈ s, Real.log p = Chebyshev.theta n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤ (Real.log 2 - c) * n)
    (hc : 0 ≤ c) (hn : 0 < n) :
    Real.log 2 * c * Real.sqrt n * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference s σ| := by
  have hθ : c * n ≤ ∑ p ∈ s, Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge n
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := slope_sum_ge_of_theta hs (by exact_mod_cast hn) hθ
  have hK0 : 0 ≤ Real.log 2 * c * Real.sqrt n := by
    positivity
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope hK0

end GppThresholdSeparation

#print axioms GppThresholdSeparation.threshold_separation_abs

namespace GppThresholdMonotone

theorem threshold_step_of_ratio {n : ℝ} (hn : 443 ≤ n)
    (hratio : (Real.log n + 2) / Real.sqrt n ≤ 39 / 100)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 1 / 10) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 1 / 10) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by
      field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 444 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt21 : (21 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt21, hsqrt]
  have ha : (0.593 : ℝ) < Real.log 2 - 1 / 10 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

end GppThresholdMonotone

#print axioms GppThresholdMonotone.threshold_step_of_ratio

namespace GppThresholdAll

theorem log450_upper : Real.log 450 < (6.10925 : ℝ) := by
  have hdecomp : Real.log 450 =
      Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (450 : ℝ) = 2 * 3^2 * 5^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem log443_upper : Real.log 443 < (6.094 : ℝ) := by
  have heq : Real.log 443 =
      Real.log 450 - Real.log (450 / 443 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hratio : (1 : ℝ) - (450 / 443 : ℝ)⁻¹ ≤
      Real.log (450 / 443 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [heq]
  have h450 := log450_upper
  norm_num at hratio ⊢
  linarith

theorem log444_upper : Real.log 444 < (6.096 : ℝ) := by
  have heq : Real.log 444 =
      Real.log 450 - Real.log (450 / 444 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hratio : (1 : ℝ) - (450 / 444 : ℝ)⁻¹ ≤
      Real.log (450 / 444 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [heq]
  have h450 := log450_upper
  norm_num at hratio ⊢
  linarith

theorem ratio_bound {n : ℝ} (hn : 443 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 39 / 100 := by
  have hsqrt443 : (21.04 : ℝ) < Real.sqrt 443 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbase : (Real.log 443 + 2) / Real.sqrt 443 ≤ 39 / 100 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have hlog := log443_upper
    nlinarith
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact hbase
  · have hshift := GppPeakTail.log_ratio_lt
      (x := Real.exp 2 * 443) (y := Real.exp 2 * n)
      (by
        rw [Real.log_mul (Real.exp_ne_zero 2) (by norm_num),
          Real.log_exp]
        have hlog443 : 0 < Real.log 443 :=
          Real.log_pos (by norm_num)
        linarith)
      (by
        apply mul_lt_mul_of_pos_left hlt (Real.exp_pos 2))
      (by positivity)
    rw [Real.log_mul (Real.exp_ne_zero 2) (by linarith),
      Real.log_mul (Real.exp_ne_zero 2) (by norm_num),
      Real.log_exp] at hshift
    have hdiv : Real.exp 2 * n / (Real.exp 2 * 443) = n / 443 := by
      field_simp
    rw [hdiv, Real.sqrt_div (by linarith)] at hshift
    have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have hsqrt443pos : 0 < Real.sqrt 443 :=
      Real.sqrt_pos.2 (by norm_num)
    rw [div_le_iff₀ hsqrtn]
    rw [div_le_iff₀ hsqrt443pos] at hbase
    field_simp at hshift
    nlinarith [hshift, hbase, hsqrtn, hsqrt443pos]

theorem threshold_443 :
    Real.log 444 + 2 * Real.sqrt 443 * Real.log 443 ≤
      (Real.log 2 - 1 / 10) * 443 := by
  have hsqrt : Real.sqrt 443 < (21.048 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 443 * Real.log 443 <
      21.048 * 6.094 :=
    mul_lt_mul'' hsqrt log443_upper (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog444 := log444_upper
  have hlog2 := Real.log_two_gt_d9
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (443 + k + 1) +
        2 * Real.sqrt (443 + k) * Real.log (443 + k) ≤
        (Real.log 2 - 1 / 10) * (443 + k) := by
  induction k with
  | zero =>
      norm_num
      exact threshold_443
  | succ k ih =>
      have hstep := GppThresholdMonotone.threshold_step_of_ratio
        (n := 443 + k)
        (by positivity)
        (ratio_bound (by positivity))
        ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

end GppThresholdAll

#print axioms GppThresholdAll.ratio_bound
#print axioms GppThresholdAll.threshold_all

namespace GppConcreteSeparation

noncomputable def primeRealSet (n : ℕ) : Finset ℝ :=
  (Nat.primesLE n).image Nat.cast

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    Real.log 2 * (1 / 10) * Real.sqrt (443 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (primeRealSet (443 + k)) σ| := by
  apply GppThresholdSeparation.threshold_separation_abs
    (s := primeRealSet (443 + k)) (n := 443 + k)
    (σ := σ) (c := 1 / 10)
  · intro p hp
    unfold primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  · unfold primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (443 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  · have h := GppThresholdAll.threshold_all k
    push_cast at h ⊢
    convert h using 2 <;> ring
  · norm_num
  · omega

end GppConcreteSeparation

#print axioms GppConcreteSeparation.concrete_separation

namespace GppSharpSeparation

theorem slope_sum_ge_two {s : Finset ℝ} {N c : ℝ}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ N) (hN : 0 < N)
    (hθ : c * N ≤ ∑ p ∈ s, Real.log p) :
    2 * Real.log 2 * c * Real.sqrt N ≤
      ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
  have hgrowth := GppSlopeGrowth.slope_growth hs
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ' : 2 * Real.log 2 * c * Real.sqrt N ≤
      2 * (Real.log 2 * ((∑ p ∈ s, Real.log p) / Real.sqrt N)) := by
    field_simp
    nlinarith [hθ, hlog2, Real.sqrt_nonneg N,
      Real.mul_self_sqrt hN.le]
  calc 2 * Real.log 2 * c * Real.sqrt N
      ≤ 2 * (Real.log 2 * ((∑ p ∈ s, Real.log p) / Real.sqrt N)) := hθ'
    _ ≤ 2 * ∑ p ∈ s, (Real.log p)^2 / Real.sqrt p := by
        linarith [hgrowth]
    _ = ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        unfold GppCentreSeparation.slopeCoeff
        ring

theorem concrete_separation_two (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (1 / 10) * Real.sqrt (443 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (443 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (443 + k),
      2 ≤ p ∧ p ≤ (443 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (443 + k),
        Real.log p = Chebyshev.theta (443 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (443 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (1 / 10 : ℝ) * (443 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (443 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (443 + k)
    have hthreshold := GppThresholdAll.threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := slope_sum_ge_two hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppSharpSeparation

#print axioms GppSharpSeparation.concrete_separation_two

namespace GppThresholdFifth

theorem log750_lower : (6.62007 : ℝ) < Real.log 750 := by
  have hdecomp : Real.log 750 =
      Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [show (750 : ℝ) = 2 * 3 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log750_upper : Real.log 750 < (6.62008 : ℝ) := by
  have hdecomp : Real.log 750 =
      Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [show (750 : ℝ) = 2 * 3 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_746_killed :
    ¬ Real.log 747 + 2 * Real.sqrt 746 * Real.log 746 ≤
      (Real.log 2 - 1 / 5) * 746 := by
  intro h
  have hlog746 : (6.61471 : ℝ) < Real.log 746 := by
    have heq : Real.log 746 =
        Real.log 750 - Real.log (750 / 746 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (750 / 746 : ℝ) ≤ 4 / 746 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 750 / 746 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h750 := log750_lower
    linarith
  have hlog747 : Real.log 746 < Real.log 747 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (27.313 : ℝ) < Real.sqrt 746 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (27.313 : ℝ) * 6.61471 <
      Real.sqrt 746 * Real.log 746 :=
    mul_lt_mul'' hsqrt hlog746 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_747 :
    Real.log 748 + 2 * Real.sqrt 747 * Real.log 747 ≤
      (Real.log 2 - 1 / 5) * 747 := by
  have hlog747 : Real.log 747 < (6.61608 : ℝ) := by
    have heq : Real.log 747 =
        Real.log 750 - Real.log (750 / 747 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (750 / 747 : ℝ)⁻¹ ≤
        Real.log (750 / 747 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h750 := log750_upper
    norm_num at hratio ⊢
    linarith
  have hlog748 : Real.log 748 < (6.61741 : ℝ) := by
    have heq : Real.log 748 =
        Real.log 750 - Real.log (750 / 748 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (750 / 748 : ℝ)⁻¹ ≤
        Real.log (750 / 748 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h750 := log750_upper
    norm_num at hratio ⊢
    linarith
  have hsqrt : Real.sqrt 747 < (27.331 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 747 * Real.log 747 <
      27.331 * 6.61608 :=
    mul_lt_mul'' hsqrt hlog747 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdFifth

#print axioms GppThresholdFifth.threshold_746_killed
#print axioms GppThresholdFifth.threshold_747

namespace GppRatioAntitone

theorem ratio_le_of_le {N0 n a : ℝ} (hN0 : 8 ≤ N0) (hn : N0 ≤ n)
    (hdatum : (Real.log N0 + 2) / Real.sqrt N0 ≤ a) :
    (Real.log n + 2) / Real.sqrt n ≤ a := by
  have hN0pos : 0 < N0 := by linarith
  have hnpos : 0 < n := by linarith
  have hexp2 : Real.exp 2 ≤ N0 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos 1]
  have hcoeff := GppPeakAssembly.coeff_antitoneOn hexp2
    (le_trans hexp2 hn) hn
  have hsqrt : Real.sqrt N0 ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt hn
  have hsqrtpos : 0 < Real.sqrt N0 := Real.sqrt_pos.2 hN0pos
  have hsqrtposn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hdecomp : ∀ x : ℝ, x ≠ 0 →
      (Real.log x + 2) / Real.sqrt x =
        GppPrimeCoefficients.primeCoeff x / 2 + 2 / Real.sqrt x := by
    intro x hx
    unfold GppPrimeCoefficients.primeCoeff
    field_simp
    ring
  rw [hdecomp n (ne_of_gt hnpos)]
  have hdatum' := hdatum
  rw [hdecomp N0 (ne_of_gt hN0pos)] at hdatum'
  have h2sqrt : 2 / Real.sqrt n ≤ 2 / Real.sqrt N0 :=
    by gcongr
  linarith

end GppRatioAntitone

namespace GppThresholdFifthAll

theorem ratio_bound {n : ℝ} (hn : 747 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 34 / 100 := by
  have hlog747 : Real.log 747 < (6.61608 : ℝ) := by
    have heq : Real.log 747 =
        Real.log 750 - Real.log (750 / 747 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (750 / 747 : ℝ)⁻¹ ≤
        Real.log (750 / 747 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h750 := GppThresholdFifth.log750_upper
    norm_num at hratio ⊢
    linarith
  have hsqrt747 : (27.33 : ℝ) < Real.sqrt 747 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbase : (Real.log 747 + 2) / Real.sqrt 747 ≤ 34 / 100 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact hbase
  · have hshift := GppPeakTail.log_ratio_lt
      (x := Real.exp 2 * 747) (y := Real.exp 2 * n)
      (by
        rw [Real.log_mul (Real.exp_ne_zero 2) (by norm_num),
          Real.log_exp]
        have hlog : 0 < Real.log 747 := Real.log_pos (by norm_num)
        linarith)
      (by apply mul_lt_mul_of_pos_left hlt (Real.exp_pos 2))
      (by positivity)
    rw [Real.log_mul (Real.exp_ne_zero 2) (by linarith),
      Real.log_mul (Real.exp_ne_zero 2) (by norm_num),
      Real.log_exp] at hshift
    have hdiv : Real.exp 2 * n / (Real.exp 2 * 747) = n / 747 := by
      field_simp
    rw [hdiv, Real.sqrt_div (by linarith)] at hshift
    have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have hsqrtpos : 0 < Real.sqrt 747 :=
      Real.sqrt_pos.2 (by norm_num)
    rw [div_le_iff₀ hsqrtn]
    rw [div_le_iff₀ hsqrtpos] at hbase
    field_simp at hshift
    nlinarith [hshift, hbase, hsqrtn, hsqrtpos]

theorem threshold_step {n : ℝ} (hn : 747 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 1 / 5) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 1 / 5) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 748 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt27 : (27 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt27, hsqrt]
  have ha : (0.493 : ℝ) < Real.log 2 - 1 / 5 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (747 + k + 1) +
        2 * Real.sqrt (747 + k) * Real.log (747 + k) ≤
        (Real.log 2 - 1 / 5) * (747 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdFifth.threshold_747
  | succ k ih =>
      have hstep := threshold_step (n := 747 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (1 / 5) * Real.sqrt (747 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (747 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (747 + k),
      2 ≤ p ∧ p ≤ (747 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (747 + k),
        Real.log p = Chebyshev.theta (747 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (747 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (1 / 5 : ℝ) * (747 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (747 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (747 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdFifthAll

#print axioms GppThresholdFifthAll.threshold_all
#print axioms GppThresholdFifthAll.concrete_separation

namespace GppThresholdThreeTenths

theorem log1440_lower : (7.27239 : ℝ) < Real.log 1440 := by
  have hdecomp : Real.log 1440 =
      5 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (1440 : ℝ) = 2^5 * 3^2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log1440_upper : Real.log 1440 < (7.27240 : ℝ) := by
  have hdecomp : Real.log 1440 =
      5 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (1440 : ℝ) = 2^5 * 3^2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_1392_killed :
    ¬ Real.log 1393 + 2 * Real.sqrt 1392 * Real.log 1392 ≤
      (Real.log 2 - 3 / 10) * 1392 := by
  intro h
  have hlog1392 : (7.23791 : ℝ) < Real.log 1392 := by
    have heq : Real.log 1392 =
        Real.log 1440 - Real.log (1440 / 1392 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (1440 / 1392 : ℝ) ≤ 48 / 1392 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1440 / 1392 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h1440 := log1440_lower
    linarith
  have hlog1393 : Real.log 1392 < Real.log 1393 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (37.309 : ℝ) < Real.sqrt 1392 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (37.309 : ℝ) * 7.23791 <
      Real.sqrt 1392 * Real.log 1392 :=
    mul_lt_mul'' hsqrt hlog1392 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_1393 :
    Real.log 1394 + 2 * Real.sqrt 1393 * Real.log 1393 ≤
      (Real.log 2 - 3 / 10) * 1393 := by
  have hratio : (0.03317 : ℝ) < Real.log (1440 / 1393 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.03317)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog1393 : Real.log 1393 < (7.23923 : ℝ) := by
    have heq : Real.log 1393 =
        Real.log 1440 - Real.log (1440 / 1393 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h1440 := log1440_upper
    linarith
  have hlog1394 : Real.log 1394 < (7.23995 : ℝ) := by
    have hinc : Real.log 1394 ≤ Real.log 1393 + 1 / 1393 := by
      have heq : Real.log 1394 =
          Real.log 1393 + Real.log (1394 / 1393 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1394 / 1393 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 1393 < (37.324 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 1393 * Real.log 1393 <
      37.324 * 7.23923 :=
    mul_lt_mul'' hsqrt hlog1393 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdThreeTenths

#print axioms GppThresholdThreeTenths.threshold_1392_killed
#print axioms GppThresholdThreeTenths.threshold_1393

namespace GppThresholdThreeTenthsAll

theorem ratio_bound {n : ℝ} (hn : 1393 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 34 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 1393 < 7.27240 + 0.03 := by
    have hanchor := GppThresholdThreeTenths.log1440_upper
    have hdiff : Real.log 1393 ≤ Real.log 1440 + 0.03 := by
      by_cases hle : (1393 : ℝ) ≤ 1440
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 1393 =
            Real.log 1440 + Real.log (1393 / 1440 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 1393 / 1440 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (37 : ℝ) ≤ Real.sqrt 1393 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 1393 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 3 / 10) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 3 / 10) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 1394 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt37 : (37 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt37, hsqrt]
  have ha : (0.393 : ℝ) < Real.log 2 - 3 / 10 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (1393 + k + 1) +
        2 * Real.sqrt (1393 + k) * Real.log (1393 + k) ≤
        (Real.log 2 - 3 / 10) * (1393 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdThreeTenths.threshold_1393
  | succ k ih =>
      have hstep := threshold_step (n := 1393 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (3 / 10) * Real.sqrt (1393 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (1393 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (1393 + k),
      2 ≤ p ∧ p ≤ (1393 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (1393 + k),
        Real.log p = Chebyshev.theta (1393 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (1393 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (3 / 10 : ℝ) * (1393 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (1393 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (1393 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdThreeTenthsAll

#print axioms GppThresholdThreeTenthsAll.threshold_all
#print axioms GppThresholdThreeTenthsAll.concrete_separation

namespace GppThresholdTwoFifths

theorem log3072_lower : (8.03008 : ℝ) < Real.log 3072 := by
  have hdecomp : Real.log 3072 =
      10 * Real.log 2 + Real.log 3 := by
    rw [show (3072 : ℝ) = 2^10 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  linarith

theorem log3072_upper : Real.log 3072 < (8.03009 : ℝ) := by
  have hdecomp : Real.log 3072 =
      10 * Real.log 2 + Real.log 3 := by
    rw [show (3072 : ℝ) = 2^10 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem threshold_3050_killed :
    ¬ Real.log 3051 + 2 * Real.sqrt 3050 * Real.log 3050 ≤
      (Real.log 2 - 2 / 5) * 3050 := by
  intro h
  have hlog3050 : (8.02287 : ℝ) < Real.log 3050 := by
    have heq : Real.log 3050 =
        Real.log 3072 - Real.log (3072 / 3050 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (3072 / 3050 : ℝ) ≤ 22 / 3050 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 3072 / 3050 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h3072 := log3072_lower
    linarith
  have hlog3051 : Real.log 3050 < Real.log 3051 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (55.226 : ℝ) < Real.sqrt 3050 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (55.226 : ℝ) * 8.02287 <
      Real.sqrt 3050 * Real.log 3050 :=
    mul_lt_mul'' hsqrt hlog3050 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_3051 :
    Real.log 3052 + 2 * Real.sqrt 3051 * Real.log 3051 ≤
      (Real.log 2 - 2 / 5) * 3051 := by
  have hlog3051 : Real.log 3051 < (8.02325 : ℝ) := by
    have heq : Real.log 3051 =
        Real.log 3072 - Real.log (3072 / 3051 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (3072 / 3051 : ℝ)⁻¹ ≤
        Real.log (3072 / 3051 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h3072 := log3072_upper
    norm_num at hratio ⊢
    linarith
  have hlog3052 : Real.log 3052 < (8.02358 : ℝ) := by
    have heq : Real.log 3052 =
        Real.log 3072 - Real.log (3072 / 3052 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (3072 / 3052 : ℝ)⁻¹ ≤
        Real.log (3072 / 3052 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h3072 := log3072_upper
    norm_num at hratio ⊢
    linarith
  have hsqrt : Real.sqrt 3051 < (55.236 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 3051 * Real.log 3051 <
      55.236 * 8.02325 :=
    mul_lt_mul'' hsqrt hlog3051 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdTwoFifths

#print axioms GppThresholdTwoFifths.threshold_3050_killed
#print axioms GppThresholdTwoFifths.threshold_3051

namespace GppThresholdTwoFifthsAll

theorem ratio_bound {n : ℝ} (hn : 3051 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 29 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 3051 < 8.03009 + 0.03 := by
    have hanchor := GppThresholdTwoFifths.log3072_upper
    have hdiff : Real.log 3051 ≤ Real.log 3072 + 0.03 := by
      by_cases hle : (3051 : ℝ) ≤ 3072
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 3051 =
            Real.log 3072 + Real.log (3051 / 3072 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 3051 / 3072 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (55 : ℝ) ≤ Real.sqrt 3051 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 3051 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 2 / 5) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 2 / 5) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 3052 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt55 : (55 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt55, hsqrt]
  have ha : (0.293 : ℝ) < Real.log 2 - 2 / 5 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (3051 + k + 1) +
        2 * Real.sqrt (3051 + k) * Real.log (3051 + k) ≤
        (Real.log 2 - 2 / 5) * (3051 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdTwoFifths.threshold_3051
  | succ k ih =>
      have hstep := threshold_step (n := 3051 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (2 / 5) * Real.sqrt (3051 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (3051 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (3051 + k),
      2 ≤ p ∧ p ≤ (3051 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (3051 + k),
        Real.log p = Chebyshev.theta (3051 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (3051 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (2 / 5 : ℝ) * (3051 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (3051 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (3051 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdTwoFifthsAll

#print axioms GppThresholdTwoFifthsAll.threshold_all
#print axioms GppThresholdTwoFifthsAll.concrete_separation

namespace GppThresholdHalf

theorem log9000_lower : (9.10497985 : ℝ) < Real.log 9000 := by
  have hdecomp : Real.log 9000 =
      3 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 := by
    rw [show (9000 : ℝ) = 2^3 * 3^2 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log9000_upper : Real.log 9000 < (9.10497986 : ℝ) := by
  have hdecomp : Real.log 9000 =
      3 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 := by
    rw [show (9000 : ℝ) = 2^3 * 3^2 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_8977_killed :
    ¬ Real.log 8978 + 2 * Real.sqrt 8977 * Real.log 8977 ≤
      (Real.log 2 - 1 / 2) * 8977 := by
  intro h
  have hlog8977 : (9.10241775 : ℝ) < Real.log 8977 := by
    have heq : Real.log 8977 =
        Real.log 9000 - Real.log (9000 / 8977 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (9000 / 8977 : ℝ) ≤ 23 / 8977 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 9000 / 8977 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h9000 := log9000_lower
    linarith
  have hlog8978 : Real.log 8977 < Real.log 8978 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (94.747 : ℝ) < Real.sqrt 8977 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (94.747 : ℝ) * 9.10241775 <
      Real.sqrt 8977 * Real.log 8977 :=
    mul_lt_mul'' hsqrt hlog8977 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_8978 :
    Real.log 8979 + 2 * Real.sqrt 8978 * Real.log 8978 ≤
      (Real.log 2 - 1 / 2) * 8978 := by
  have hratio : (0.00244743 : ℝ) <
      Real.log (9000 / 8978 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00244743)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog8978 : Real.log 8978 < (9.10253243 : ℝ) := by
    have heq : Real.log 8978 =
        Real.log 9000 - Real.log (9000 / 8978 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h9000 := log9000_upper
    linarith
  have hlog8979 : Real.log 8979 < (9.10264383 : ℝ) := by
    have hinc : Real.log 8979 ≤ Real.log 8978 + 1 / 8978 := by
      have heq : Real.log 8979 =
          Real.log 8978 + Real.log (8979 / 8978 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 8979 / 8978 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 8978 < (94.75231 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 8978 * Real.log 8978 <
      94.75231 * 9.10253243 :=
    mul_lt_mul'' hsqrt hlog8978 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdHalf

#print axioms GppThresholdHalf.threshold_8977_killed
#print axioms GppThresholdHalf.threshold_8978

namespace GppThresholdHalfAll

theorem ratio_bound {n : ℝ} (hn : 8978 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 19 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 8978 < 9.10497986 + 0.03 := by
    have hanchor := GppThresholdHalf.log9000_upper
    have hdiff : Real.log 8978 ≤ Real.log 9000 + 0.03 := by
      by_cases hle : (8978 : ℝ) ≤ 9000
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 8978 =
            Real.log 9000 + Real.log (8978 / 9000 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 8978 / 9000 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (94 : ℝ) ≤ Real.sqrt 8978 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 8978 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 1 / 2) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 1 / 2) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 8979 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt94 : (94 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt94, hsqrt]
  have ha : (0.193 : ℝ) < Real.log 2 - 1 / 2 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (8978 + k + 1) +
        2 * Real.sqrt (8978 + k) * Real.log (8978 + k) ≤
        (Real.log 2 - 1 / 2) * (8978 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdHalf.threshold_8978
  | succ k ih =>
      have hstep := threshold_step (n := 8978 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (1 / 2) * Real.sqrt (8978 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (8978 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (8978 + k),
      2 ≤ p ∧ p ≤ (8978 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (8978 + k),
        Real.log p = Chebyshev.theta (8978 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (8978 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (1 / 2 : ℝ) * (8978 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (8978 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (8978 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdHalfAll

#print axioms GppThresholdHalfAll.threshold_all
#print axioms GppThresholdHalfAll.concrete_separation

namespace GppThresholdElevenTwentieths

theorem log19200_lower : (9.86266555 : ℝ) < Real.log 19200 := by
  have hdecomp : Real.log 19200 =
      8 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (19200 : ℝ) = 2^8 * 3 * 5^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log19200_upper : Real.log 19200 < (9.86266556 : ℝ) := by
  have hdecomp : Real.log 19200 =
      8 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (19200 : ℝ) = 2^8 * 3 * 5^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_19106_killed :
    ¬ Real.log 19107 + 2 * Real.sqrt 19106 * Real.log 19106 ≤
      (Real.log 2 - 11 / 20) * 19106 := by
  intro h
  have hlog19106 : (9.85774562 : ℝ) < Real.log 19106 := by
    have heq : Real.log 19106 =
        Real.log 19200 - Real.log (19200 / 19106 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (19200 / 19106 : ℝ) ≤ 94 / 19106 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 19200 / 19106 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h19200 := log19200_lower
    linarith
  have hlog19107 : Real.log 19106 < Real.log 19107 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (138.22445 : ℝ) < Real.sqrt 19106 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (138.22445 : ℝ) * 9.85774562 <
      Real.sqrt 19106 * Real.log 19106 :=
    mul_lt_mul'' hsqrt hlog19106 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_19107 :
    Real.log 19108 + 2 * Real.sqrt 19107 * Real.log 19107 ≤
      (Real.log 2 - 11 / 20) * 19107 := by
  have hratio : (0.00485548 : ℝ) <
      Real.log (19200 / 19107 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00485548)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog19107 : Real.log 19107 < (9.85781008 : ℝ) := by
    have heq : Real.log 19107 =
        Real.log 19200 - Real.log (19200 / 19107 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h19200 := log19200_upper
    linarith
  have hlog19108 : Real.log 19108 < (9.85786242 : ℝ) := by
    have hinc : Real.log 19108 ≤ Real.log 19107 + 1 / 19107 := by
      have heq : Real.log 19108 =
          Real.log 19107 + Real.log (19108 / 19107 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 19108 / 19107 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 19107 < (138.22808 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 19107 * Real.log 19107 <
      138.22808 * 9.85781008 :=
    mul_lt_mul'' hsqrt hlog19107 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdElevenTwentieths

#print axioms GppThresholdElevenTwentieths.threshold_19106_killed
#print axioms GppThresholdElevenTwentieths.threshold_19107

namespace GppThresholdElevenTwentiethsAll

theorem ratio_bound {n : ℝ} (hn : 19107 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 14 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 19107 < 9.86266556 + 0.03 := by
    have hanchor := GppThresholdElevenTwentieths.log19200_upper
    have hdiff : Real.log 19107 ≤ Real.log 19200 + 0.03 := by
      by_cases hle : (19107 : ℝ) ≤ 19200
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 19107 =
            Real.log 19200 + Real.log (19107 / 19200 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 19107 / 19200 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (138 : ℝ) ≤ Real.sqrt 19107 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 19107 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 11 / 20) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 11 / 20) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 19108 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt138 : (138 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt138, hsqrt]
  have ha : (0.143 : ℝ) < Real.log 2 - 11 / 20 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (19107 + k + 1) +
        2 * Real.sqrt (19107 + k) * Real.log (19107 + k) ≤
        (Real.log 2 - 11 / 20) * (19107 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdElevenTwentieths.threshold_19107
  | succ k ih =>
      have hstep := threshold_step (n := 19107 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (11 / 20) * Real.sqrt (19107 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (19107 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (19107 + k),
      2 ≤ p ∧ p ≤ (19107 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (19107 + k),
        Real.log p = Chebyshev.theta (19107 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (19107 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (11 / 20 : ℝ) * (19107 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (19107 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (19107 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdElevenTwentiethsAll

#print axioms GppThresholdElevenTwentiethsAll.threshold_all
#print axioms GppThresholdElevenTwentiethsAll.concrete_separation

namespace GppThresholdThreeFifths

theorem log55296_lower : (10.92045585 : ℝ) < Real.log 55296 := by
  have hdecomp : Real.log 55296 =
      11 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (55296 : ℝ) = 2^11 * 3^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  linarith

theorem log55296_upper : Real.log 55296 < (10.92045586 : ℝ) := by
  have hdecomp : Real.log 55296 =
      11 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (55296 : ℝ) = 2^11 * 3^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem threshold_55195_killed :
    ¬ Real.log 55196 + 2 * Real.sqrt 55195 * Real.log 55195 ≤
      (Real.log 2 - 3 / 5) * 55195 := by
  intro h
  have hlog55195 : (10.91862597 : ℝ) < Real.log 55195 := by
    have heq : Real.log 55195 =
        Real.log 55296 - Real.log (55296 / 55195 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (55296 / 55195 : ℝ) ≤ 101 / 55195 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 55296 / 55195 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h55296 := log55296_lower
    linarith
  have hlog55196 : Real.log 55195 < Real.log 55196 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (234.93616 : ℝ) < Real.sqrt 55195 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (234.93616 : ℝ) * 10.91862597 <
      Real.sqrt 55195 * Real.log 55195 :=
    mul_lt_mul'' hsqrt hlog55195 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_55196 :
    Real.log 55197 + 2 * Real.sqrt 55196 * Real.log 55196 ≤
      (Real.log 2 - 3 / 5) * 55196 := by
  have hratio : (0.00181008 : ℝ) <
      Real.log (55296 / 55196 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00181008)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog55196 : Real.log 55196 < (10.91864578 : ℝ) := by
    have heq : Real.log 55196 =
        Real.log 55296 - Real.log (55296 / 55196 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h55296 := log55296_upper
    linarith
  have hlog55197 : Real.log 55197 < (10.91866390 : ℝ) := by
    have hinc : Real.log 55197 ≤ Real.log 55196 + 1 / 55196 := by
      have heq : Real.log 55197 =
          Real.log 55196 + Real.log (55197 / 55196 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 55197 / 55196 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 55196 < (234.93829 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 55196 * Real.log 55196 <
      234.93829 * 10.91864578 :=
    mul_lt_mul'' hsqrt hlog55196 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdThreeFifths

#print axioms GppThresholdThreeFifths.threshold_55195_killed
#print axioms GppThresholdThreeFifths.threshold_55196

namespace GppThresholdThreeFifthsAll

theorem ratio_bound {n : ℝ} (hn : 55196 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 9 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 55196 < 10.92045586 + 0.03 := by
    have hanchor := GppThresholdThreeFifths.log55296_upper
    have hdiff : Real.log 55196 ≤ Real.log 55296 + 0.03 := by
      by_cases hle : (55196 : ℝ) ≤ 55296
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 55196 =
            Real.log 55296 + Real.log (55196 / 55296 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 55196 / 55296 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (234 : ℝ) ≤ Real.sqrt 55196 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 55196 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 3 / 5) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 3 / 5) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 55197 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt234 : (234 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt234, hsqrt]
  have ha : (0.093 : ℝ) < Real.log 2 - 3 / 5 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (55196 + k + 1) +
        2 * Real.sqrt (55196 + k) * Real.log (55196 + k) ≤
        (Real.log 2 - 3 / 5) * (55196 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdThreeFifths.threshold_55196
  | succ k ih =>
      have hstep := threshold_step (n := 55196 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (3 / 5) * Real.sqrt (55196 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (55196 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (55196 + k),
      2 ≤ p ∧ p ≤ (55196 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (55196 + k),
        Real.log p = Chebyshev.theta (55196 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (55196 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (3 / 5 : ℝ) * (55196 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (55196 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (55196 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdThreeFifthsAll

#print axioms GppThresholdThreeFifthsAll.threshold_all
#print axioms GppThresholdThreeFifthsAll.concrete_separation

namespace GppThresholdThirteenTwentieths

theorem log349920_lower : (12.76545983 : ℝ) < Real.log 349920 := by
  have hdecomp : Real.log 349920 =
      5 * Real.log 2 + 7 * Real.log 3 + Real.log 5 := by
    rw [show (349920 : ℝ) = 2^5 * 3^7 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log349920_upper : Real.log 349920 < (12.76545984 : ℝ) := by
  have hdecomp : Real.log 349920 =
      5 * Real.log 2 + 7 * Real.log 3 + Real.log 5 := by
    rw [show (349920 : ℝ) = 2^5 * 3^7 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_350869_killed :
    ¬ Real.log 350870 + 2 * Real.sqrt 350869 * Real.log 350869 ≤
      (Real.log 2 - 13 / 20) * 350869 := by
  intro h
  have hratio : (0.00270832 : ℝ) <
      Real.log (350869 / 349920 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00270832)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog350869 : (12.76816815 : ℝ) < Real.log 350869 := by
    have heq : Real.log 350869 =
        Real.log 349920 + Real.log (350869 / 349920 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h349920 := log349920_lower
    linarith
  have hlog350870 : Real.log 350869 < Real.log 350870 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (592.34196 : ℝ) < Real.sqrt 350869 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (592.34196 : ℝ) * 12.76816815 <
      Real.sqrt 350869 * Real.log 350869 :=
    mul_lt_mul'' hsqrt hlog350869 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_350870 :
    Real.log 350871 + 2 * Real.sqrt 350870 * Real.log 350870 ≤
      (Real.log 2 - 13 / 20) * 350870 := by
  have hlog350870 : Real.log 350870 < (12.76817475 : ℝ) := by
    have heq : Real.log 350870 =
        Real.log 349920 + Real.log (350870 / 349920 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (350870 / 349920 : ℝ) ≤
        950 / 349920 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 350870 / 349920 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h349920 := log349920_upper
    linarith
  have hlog350871 : Real.log 350871 < (12.76817761 : ℝ) := by
    have hinc : Real.log 350871 ≤
        Real.log 350870 + 1 / 350870 := by
      have heq : Real.log 350871 =
          Real.log 350870 + Real.log (350871 / 350870 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 350871 / 350870 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 350870 < (592.34281 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 350870 * Real.log 350870 <
      592.34281 * 12.76817475 :=
    mul_lt_mul'' hsqrt hlog350870 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdThirteenTwentieths

#print axioms GppThresholdThirteenTwentieths.threshold_350869_killed
#print axioms GppThresholdThirteenTwentieths.threshold_350870

namespace GppThresholdThirteenTwentiethsAll

theorem ratio_bound {n : ℝ} (hn : 350870 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 4 / 100 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 350870 < 12.76545984 + 0.03 := by
    have hanchor := GppThresholdThirteenTwentieths.log349920_upper
    have hdiff : Real.log 350870 ≤ Real.log 349920 + 0.03 := by
      by_cases hle : (350870 : ℝ) ≤ 349920
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 350870 =
            Real.log 349920 + Real.log (350870 / 349920 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 350870 / 349920 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (592 : ℝ) ≤ Real.sqrt 350870 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 350870 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 13 / 20) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 13 / 20) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 350871 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt592 : (592 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt592, hsqrt]
  have ha : (0.043 : ℝ) < Real.log 2 - 13 / 20 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (350870 + k + 1) +
        2 * Real.sqrt (350870 + k) * Real.log (350870 + k) ≤
        (Real.log 2 - 13 / 20) * (350870 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdThirteenTwentieths.threshold_350870
  | succ k ih =>
      have hstep := threshold_step (n := 350870 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (13 / 20) * Real.sqrt (350870 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (350870 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (350870 + k),
      2 ≤ p ∧ p ≤ (350870 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (350870 + k),
        Real.log p = Chebyshev.theta (350870 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (350870 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (13 / 20 : ℝ) * (350870 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (350870 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (350870 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdThirteenTwentiethsAll

#print axioms GppThresholdThirteenTwentiethsAll.threshold_all
#print axioms GppThresholdThirteenTwentiethsAll.concrete_separation

namespace GppThresholdTwoThirds

theorem log1105920_lower : (13.91618812 : ℝ) < Real.log 1105920 := by
  have hdecomp : Real.log 1105920 =
      13 * Real.log 2 + 3 * Real.log 3 + Real.log 5 := by
    rw [show (1105920 : ℝ) = 2^13 * 3^3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log1105920_upper : Real.log 1105920 < (13.91618813 : ℝ) := by
  have hdecomp : Real.log 1105920 =
      13 * Real.log 2 + 3 * Real.log 3 + Real.log 5 := by
    rw [show (1105920 : ℝ) = 2^13 * 3^3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_1105732_killed :
    ¬ Real.log 1105733 + 2 * Real.sqrt 1105732 * Real.log 1105732 ≤
      (Real.log 2 - 2 / 3) * 1105732 := by
  intro h
  have hlog1105732 : (13.91601809 : ℝ) < Real.log 1105732 := by
    have heq : Real.log 1105732 =
        Real.log 1105920 - Real.log (1105920 / 1105732 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : Real.log (1105920 / 1105732 : ℝ) ≤
        188 / 1105732 := by
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1105920 / 1105732 by norm_num)
      norm_num at hle ⊢
      linarith
    rw [heq]
    have h1105920 := log1105920_lower
    linarith
  have hlog1105733 : Real.log 1105732 < Real.log 1105733 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (1051.53792 : ℝ) < Real.sqrt 1105732 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (1051.53792 : ℝ) * 13.91601809 <
      Real.sqrt 1105732 * Real.log 1105732 :=
    mul_lt_mul'' hsqrt hlog1105732 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_1105733 :
    Real.log 1105734 + 2 * Real.sqrt 1105733 * Real.log 1105733 ≤
      (Real.log 2 - 2 / 3) * 1105733 := by
  have hlog1105733 : Real.log 1105733 < (13.91601904 : ℝ) := by
    have heq : Real.log 1105733 =
        Real.log 1105920 - Real.log (1105920 / 1105733 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hratio : (1 : ℝ) - (1105920 / 1105733 : ℝ)⁻¹ ≤
        Real.log (1105920 / 1105733 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    rw [heq]
    have h1105920 := log1105920_upper
    norm_num at hratio ⊢
    linarith
  have hlog1105734 : Real.log 1105734 < (13.91601995 : ℝ) := by
    have hinc : Real.log 1105734 ≤
        Real.log 1105733 + 1 / 1105733 := by
      have heq : Real.log 1105734 =
          Real.log 1105733 + Real.log (1105734 / 1105733 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1105734 / 1105733 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 1105733 < (1051.5384 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 1105733 * Real.log 1105733 <
      1051.5384 * 13.91601904 :=
    mul_lt_mul'' hsqrt hlog1105733 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdTwoThirds

#print axioms GppThresholdTwoThirds.threshold_1105732_killed
#print axioms GppThresholdTwoThirds.threshold_1105733

namespace GppThresholdTwoThirdsAll

theorem ratio_bound {n : ℝ} (hn : 1105733 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 25 / 1000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 1105733 < 13.91618813 + 0.03 := by
    have hanchor := GppThresholdTwoThirds.log1105920_upper
    have hdiff : Real.log 1105733 ≤ Real.log 1105920 + 0.03 := by
      by_cases hle : (1105733 : ℝ) ≤ 1105920
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 1105733 =
            Real.log 1105920 + Real.log (1105733 / 1105920 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 1105733 / 1105920 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (1051 : ℝ) ≤ Real.sqrt 1105733 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 1105733 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 2 / 3) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 2 / 3) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 1105734 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt1051 : (1051 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt1051, hsqrt]
  have ha : (0.026 : ℝ) < Real.log 2 - 2 / 3 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (1105733 + k + 1) +
        2 * Real.sqrt (1105733 + k) * Real.log (1105733 + k) ≤
        (Real.log 2 - 2 / 3) * (1105733 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdTwoThirds.threshold_1105733
  | succ k ih =>
      have hstep := threshold_step (n := 1105733 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (2 / 3) * Real.sqrt (1105733 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (1105733 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (1105733 + k),
      2 ≤ p ∧ p ≤ (1105733 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (1105733 + k),
        Real.log p = Chebyshev.theta (1105733 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (1105733 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (2 / 3 : ℝ) * (1105733 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (1105733 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (1105733 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdTwoThirdsAll

#print axioms GppThresholdTwoThirdsAll.threshold_all
#print axioms GppThresholdTwoThirdsAll.concrete_separation

namespace GppThresholdSixtySevenHundredths

theorem log1518750_lower : (14.23339818 : ℝ) < Real.log 1518750 := by
  have hdecomp : Real.log 1518750 =
      Real.log 2 + 5 * Real.log 3 + 5 * Real.log 5 := by
    rw [show (1518750 : ℝ) = 2 * 3^5 * 5^5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log1518750_upper : Real.log 1518750 < (14.23339819 : ℝ) := by
  have hdecomp : Real.log 1518750 =
      Real.log 2 + 5 * Real.log 3 + 5 * Real.log 5 := by
    rw [show (1518750 : ℝ) = 2 * 3^5 * 5^5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_1512852_killed :
    ¬ Real.log 1512853 + 2 * Real.sqrt 1512852 * Real.log 1512852 ≤
      (Real.log 2 - 67 / 100) * 1512852 := by
  intro h
  have hratio : Real.log (1518750 / 1512852 : ℝ) ≤ 0.00389101 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.00389101) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog1512852 : (14.22950717 : ℝ) < Real.log 1512852 := by
    have heq : Real.log 1512852 =
        Real.log 1518750 - Real.log (1518750 / 1512852 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h1518750 := log1518750_lower
    linarith
  have hlog1512853 : Real.log 1512852 < Real.log 1512853 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (1229.98048 : ℝ) < Real.sqrt 1512852 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (1229.98048 : ℝ) * 14.22950717 <
      Real.sqrt 1512852 * Real.log 1512852 :=
    mul_lt_mul'' hsqrt hlog1512852 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_1512853 :
    Real.log 1512854 + 2 * Real.sqrt 1512853 * Real.log 1512853 ≤
      (Real.log 2 - 67 / 100) * 1512853 := by
  have hratio : (0.00389035 : ℝ) <
      Real.log (1518750 / 1512853 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00389035)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog1512853 : Real.log 1512853 < (14.22950784 : ℝ) := by
    have heq : Real.log 1512853 =
        Real.log 1518750 - Real.log (1518750 / 1512853 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h1518750 := log1518750_upper
    linarith
  have hlog1512854 : Real.log 1512854 < (14.22950851 : ℝ) := by
    have hinc : Real.log 1512854 ≤
        Real.log 1512853 + 1 / 1512853 := by
      have heq : Real.log 1512854 =
          Real.log 1512853 + Real.log (1512854 / 1512853 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1512854 / 1512853 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 1512853 < (1229.9809 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 1512853 * Real.log 1512853 <
      1229.9809 * 14.22950784 :=
    mul_lt_mul'' hsqrt hlog1512853 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdSixtySevenHundredths

#print axioms GppThresholdSixtySevenHundredths.threshold_1512852_killed
#print axioms GppThresholdSixtySevenHundredths.threshold_1512853

namespace GppThresholdSixtySevenHundredthsAll

theorem ratio_bound {n : ℝ} (hn : 1512853 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 22 / 1000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 1512853 < 14.23339819 + 0.03 := by
    have hanchor := GppThresholdSixtySevenHundredths.log1518750_upper
    have hdiff : Real.log 1512853 ≤ Real.log 1518750 + 0.03 := by
      by_cases hle : (1512853 : ℝ) ≤ 1518750
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 1512853 =
            Real.log 1518750 + Real.log (1512853 / 1518750 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 1512853 / 1518750 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (1229 : ℝ) ≤ Real.sqrt 1512853 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 1512853 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 67 / 100) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 67 / 100) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 1512854 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt1229 : (1229 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt1229, hsqrt]
  have ha : (0.023 : ℝ) < Real.log 2 - 67 / 100 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (1512853 + k + 1) +
        2 * Real.sqrt (1512853 + k) * Real.log (1512853 + k) ≤
        (Real.log 2 - 67 / 100) * (1512853 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdSixtySevenHundredths.threshold_1512853
  | succ k ih =>
      have hstep := threshold_step (n := 1512853 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (67 / 100) * Real.sqrt (1512853 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (1512853 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (1512853 + k),
      2 ≤ p ∧ p ≤ (1512853 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (1512853 + k),
        Real.log p = Chebyshev.theta (1512853 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (1512853 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (67 / 100 : ℝ) * (1512853 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (1512853 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (1512853 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdSixtySevenHundredthsAll

#print axioms GppThresholdSixtySevenHundredthsAll.threshold_all
#print axioms GppThresholdSixtySevenHundredthsAll.concrete_separation

namespace GppThresholdTwentySevenFortieths

theorem log2592000_lower : (14.76794033 : ℝ) < Real.log 2592000 := by
  have hdecomp : Real.log 2592000 =
      8 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 := by
    rw [show (2592000 : ℝ) = 2^8 * 3^4 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log2592000_upper : Real.log 2592000 < (14.76794034 : ℝ) := by
  have hdecomp : Real.log 2592000 =
      8 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 := by
    rw [show (2592000 : ℝ) = 2^8 * 3^4 * 5^3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_2659914_killed :
    ¬ Real.log 2659915 + 2 * Real.sqrt 2659914 * Real.log 2659914 ≤
      (Real.log 2 - 27 / 40) * 2659914 := by
  intro h
  have hratio : (0.025864 : ℝ) <
      Real.log (2659914 / 2592000 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.025864)
      (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog2659914 : (14.79380433 : ℝ) < Real.log 2659914 := by
    have heq : Real.log 2659914 =
        Real.log 2592000 + Real.log (2659914 / 2592000 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h2592000 := log2592000_lower
    linarith
  have hlog2659915 : Real.log 2659914 < Real.log 2659915 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (1630.92427 : ℝ) < Real.sqrt 2659914 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (1630.92427 : ℝ) * 14.79380433 <
      Real.sqrt 2659914 * Real.log 2659914 :=
    mul_lt_mul'' hsqrt hlog2659914 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_2659915 :
    Real.log 2659916 + 2 * Real.sqrt 2659915 * Real.log 2659915 ≤
      (Real.log 2 - 27 / 40) * 2659915 := by
  have hratio : Real.log (2659915 / 2592000 : ℝ) ≤ 0.025865 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.025865) (by norm_num) 4
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog2659915 : Real.log 2659915 < (14.79380534 : ℝ) := by
    have heq : Real.log 2659915 =
        Real.log 2592000 + Real.log (2659915 / 2592000 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h2592000 := log2592000_upper
    linarith
  have hlog2659916 : Real.log 2659916 < (14.79380572 : ℝ) := by
    have hinc : Real.log 2659916 ≤
        Real.log 2659915 + 1 / 2659915 := by
      have heq : Real.log 2659916 =
          Real.log 2659915 + Real.log (2659916 / 2659915 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 2659916 / 2659915 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 2659915 < (1630.92459 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 2659915 * Real.log 2659915 <
      1630.92459 * 14.79380534 :=
    mul_lt_mul'' hsqrt hlog2659915 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdTwentySevenFortieths

#print axioms GppThresholdTwentySevenFortieths.threshold_2659914_killed
#print axioms GppThresholdTwentySevenFortieths.threshold_2659915

namespace GppThresholdTwentySevenFortiethsAll

theorem ratio_bound {n : ℝ} (hn : 2659915 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 17 / 1000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 2659915 < 14.76794034 + 0.03 := by
    have hanchor := GppThresholdTwentySevenFortieths.log2592000_upper
    have hdiff : Real.log 2659915 ≤ Real.log 2592000 + 0.03 := by
      by_cases hle : (2659915 : ℝ) ≤ 2592000
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 2659915 =
            Real.log 2592000 + Real.log (2659915 / 2592000 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 2659915 / 2592000 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (1630 : ℝ) ≤ Real.sqrt 2659915 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 2659915 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 27 / 40) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 27 / 40) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 2659916 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt1630 : (1630 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt1630, hsqrt]
  have ha : (0.018 : ℝ) < Real.log 2 - 27 / 40 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (2659915 + k + 1) +
        2 * Real.sqrt (2659915 + k) * Real.log (2659915 + k) ≤
        (Real.log 2 - 27 / 40) * (2659915 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdTwentySevenFortieths.threshold_2659915
  | succ k ih =>
      have hstep := threshold_step (n := 2659915 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (27 / 40) * Real.sqrt (2659915 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (2659915 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (2659915 + k),
      2 ≤ p ∧ p ≤ (2659915 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (2659915 + k),
        Real.log p = Chebyshev.theta (2659915 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (2659915 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (27 / 40 : ℝ) * (2659915 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (2659915 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (2659915 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdTwentySevenFortiethsAll

#print axioms GppThresholdTwentySevenFortiethsAll.threshold_all
#print axioms GppThresholdTwentySevenFortiethsAll.concrete_separation

namespace GppThresholdSixtyEightHundredths

theorem log5598720_lower : (15.53804855 : ℝ) < Real.log 5598720 := by
  have hdecomp : Real.log 5598720 =
      9 * Real.log 2 + 7 * Real.log 3 + Real.log 5 := by
    rw [show (5598720 : ℝ) = 2^9 * 3^7 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log5598720_upper : Real.log 5598720 < (15.53804856 : ℝ) := by
  have hdecomp : Real.log 5598720 =
      9 * Real.log 2 + 7 * Real.log 3 + Real.log 5 := by
    rw [show (5598720 : ℝ) = 2^9 * 3^7 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_5588115_killed :
    ¬ Real.log 5588116 + 2 * Real.sqrt 5588115 * Real.log 5588115 ≤
      (Real.log 2 - 68 / 100) * 5588115 := by
  intro h
  have hratio : Real.log (5598720 / 5588115 : ℝ) ≤ 0.001896 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.001896) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog5588115 : (15.53615255 : ℝ) < Real.log 5588115 := by
    have heq : Real.log 5588115 =
        Real.log 5598720 - Real.log (5598720 / 5588115 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h5598720 := log5598720_lower
    linarith
  have hlog5588116 : Real.log 5588115 < Real.log 5588116 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (2363.91941 : ℝ) < Real.sqrt 5588115 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (2363.91941 : ℝ) * 15.53615255 <
      Real.sqrt 5588115 * Real.log 5588115 :=
    mul_lt_mul'' hsqrt hlog5588115 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_5588116 :
    Real.log 5588117 + 2 * Real.sqrt 5588116 * Real.log 5588116 ≤
      (Real.log 2 - 68 / 100) * 5588116 := by
  have hratio : (0.0018957 : ℝ) <
      Real.log (5598720 / 5588116 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.0018957)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog5588116 : Real.log 5588116 < (15.53615286 : ℝ) := by
    have heq : Real.log 5588116 =
        Real.log 5598720 - Real.log (5598720 / 5588116 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h5598720 := log5598720_upper
    linarith
  have hlog5588117 : Real.log 5588117 < (15.53615304 : ℝ) := by
    have hinc : Real.log 5588117 ≤
        Real.log 5588116 + 1 / 5588116 := by
      have heq : Real.log 5588117 =
          Real.log 5588116 + Real.log (5588117 / 5588116 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 5588117 / 5588116 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 5588116 < (2363.91963 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 5588116 * Real.log 5588116 <
      2363.91963 * 15.53615286 :=
    mul_lt_mul'' hsqrt hlog5588116 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdSixtyEightHundredths

#print axioms GppThresholdSixtyEightHundredths.threshold_5588115_killed
#print axioms GppThresholdSixtyEightHundredths.threshold_5588116

namespace GppThresholdSixtyEightHundredthsAll

theorem ratio_bound {n : ℝ} (hn : 5588116 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 12 / 1000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 5588116 < 15.53804856 + 0.03 := by
    have hanchor := GppThresholdSixtyEightHundredths.log5598720_upper
    have hdiff : Real.log 5588116 ≤ Real.log 5598720 + 0.03 := by
      by_cases hle : (5588116 : ℝ) ≤ 5598720
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 5588116 =
            Real.log 5598720 + Real.log (5588116 / 5598720 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 5588116 / 5598720 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (2363 : ℝ) ≤ Real.sqrt 5588116 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 5588116 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 68 / 100) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 68 / 100) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 5588117 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt2363 : (2363 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt2363, hsqrt]
  have ha : (0.013 : ℝ) < Real.log 2 - 68 / 100 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (5588116 + k + 1) +
        2 * Real.sqrt (5588116 + k) * Real.log (5588116 + k) ≤
        (Real.log 2 - 68 / 100) * (5588116 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdSixtyEightHundredths.threshold_5588116
  | succ k ih =>
      have hstep := threshold_step (n := 5588116 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (68 / 100) * Real.sqrt (5588116 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (5588116 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (5588116 + k),
      2 ≤ p ∧ p ≤ (5588116 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (5588116 + k),
        Real.log p = Chebyshev.theta (5588116 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (5588116 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (68 / 100 : ℝ) * (5588116 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (5588116 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (5588116 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdSixtyEightHundredthsAll

#print axioms GppThresholdSixtyEightHundredthsAll.threshold_all
#print axioms GppThresholdSixtyEightHundredthsAll.concrete_separation

namespace GppThresholdOneHundredThirtySevenTwoHundredths

theorem log16796160_lower : (16.63666084 : ℝ) < Real.log 16796160 := by
  have hdecomp : Real.log 16796160 =
      9 * Real.log 2 + 8 * Real.log 3 + Real.log 5 := by
    rw [show (16796160 : ℝ) = 2^9 * 3^8 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log16796160_upper : Real.log 16796160 < (16.63666085 : ℝ) := by
  have hdecomp : Real.log 16796160 =
      9 * Real.log 2 + 8 * Real.log 3 + Real.log 5 := by
    rw [show (16796160 : ℝ) = 2^9 * 3^8 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_16668022_killed :
    ¬ Real.log 16668023 + 2 * Real.sqrt 16668022 * Real.log 16668022 ≤
      (Real.log 2 - 137 / 200) * 16668022 := by
  intro h
  have hratio : Real.log (16796160 / 16668022 : ℝ) ≤ 0.0076583 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.0076583) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog16668022 : (16.62900254 : ℝ) < Real.log 16668022 := by
    have heq : Real.log 16668022 =
        Real.log 16796160 - Real.log (16796160 / 16668022 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h16796160 := log16796160_lower
    linarith
  have hlog16668023 : Real.log 16668022 < Real.log 16668023 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (4082.64889 : ℝ) < Real.sqrt 16668022 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (4082.64889 : ℝ) * 16.62900254 <
      Real.sqrt 16668022 * Real.log 16668022 :=
    mul_lt_mul'' hsqrt hlog16668022 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_16668023 :
    Real.log 16668024 + 2 * Real.sqrt 16668023 * Real.log 16668023 ≤
      (Real.log 2 - 137 / 200) * 16668023 := by
  have hratio : (0.0076581 : ℝ) <
      Real.log (16796160 / 16668023 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.0076581)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog16668023 : Real.log 16668023 < (16.62900275 : ℝ) := by
    have heq : Real.log 16668023 =
        Real.log 16796160 - Real.log (16796160 / 16668023 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h16796160 := log16796160_upper
    linarith
  have hlog16668024 : Real.log 16668024 < (16.62900281 : ℝ) := by
    have hinc : Real.log 16668024 ≤
        Real.log 16668023 + 1 / 16668023 := by
      have heq : Real.log 16668024 =
          Real.log 16668023 + Real.log (16668024 / 16668023 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 16668024 / 16668023 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 16668023 < (4082.64902 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 16668023 * Real.log 16668023 <
      4082.64902 * 16.62900275 :=
    mul_lt_mul'' hsqrt hlog16668023 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdOneHundredThirtySevenTwoHundredths

#print axioms GppThresholdOneHundredThirtySevenTwoHundredths.threshold_16668022_killed
#print axioms GppThresholdOneHundredThirtySevenTwoHundredths.threshold_16668023

namespace GppThresholdOneHundredThirtySevenTwoHundredthsAll

theorem ratio_bound {n : ℝ} (hn : 16668023 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 7 / 1000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 16668023 < 16.63666085 + 0.03 := by
    have hanchor := GppThresholdOneHundredThirtySevenTwoHundredths.log16796160_upper
    have hdiff : Real.log 16668023 ≤ Real.log 16796160 + 0.03 := by
      by_cases hle : (16668023 : ℝ) ≤ 16796160
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 16668023 =
            Real.log 16796160 + Real.log (16668023 / 16796160 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 16668023 / 16796160 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (4082 : ℝ) ≤ Real.sqrt 16668023 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 16668023 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 137 / 200) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 137 / 200) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 16668024 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt4082 : (4082 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt4082, hsqrt]
  have ha : (0.008 : ℝ) < Real.log 2 - 137 / 200 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (16668023 + k + 1) +
        2 * Real.sqrt (16668023 + k) * Real.log (16668023 + k) ≤
        (Real.log 2 - 137 / 200) * (16668023 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdOneHundredThirtySevenTwoHundredths.threshold_16668023
  | succ k ih =>
      have hstep := threshold_step (n := 16668023 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (137 / 200) * Real.sqrt (16668023 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (16668023 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (16668023 + k),
      2 ≤ p ∧ p ≤ (16668023 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (16668023 + k),
        Real.log p = Chebyshev.theta (16668023 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (16668023 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (137 / 200 : ℝ) * (16668023 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (16668023 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (16668023 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdOneHundredThirtySevenTwoHundredthsAll

#print axioms GppThresholdOneHundredThirtySevenTwoHundredthsAll.threshold_all
#print axioms GppThresholdOneHundredThirtySevenTwoHundredthsAll.concrete_separation

namespace GppThresholdSixtyNineHundredths

theorem log141717600_lower : (18.76934689 : ℝ) < Real.log 141717600 := by
  have hdecomp : Real.log 141717600 =
      5 * Real.log 2 + 11 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (141717600 : ℝ) = 2^5 * 3^11 * 5^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

theorem log141717600_upper : Real.log 141717600 < (18.76934691 : ℝ) := by
  have hdecomp : Real.log 141717600 =
      5 * Real.log 2 + 11 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (141717600 : ℝ) = 2^5 * 3^11 * 5^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  linarith

theorem threshold_142349879_killed :
    ¬ Real.log 142349880 + 2 * Real.sqrt 142349879 * Real.log 142349879 ≤
      (Real.log 2 - 69 / 100) * 142349879 := by
  intro h
  have hratio : (0.00445162 : ℝ) < Real.log (142349879 / 141717600 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.00445162)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog142349879 : (18.77379852 : ℝ) < Real.log 142349879 := by
    have heq : Real.log 142349879 =
        Real.log 141717600 + Real.log (142349879 / 141717600 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h141717600 := log141717600_lower
    linarith
  have hlog142349880 : Real.log 142349879 < Real.log 142349880 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (11931.04685 : ℝ) < Real.sqrt 142349879 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (11931.04685 : ℝ) * 18.77379852 <
      Real.sqrt 142349879 * Real.log 142349879 :=
    mul_lt_mul'' hsqrt hlog142349879 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_142350080 :
    Real.log 142350081 + 2 * Real.sqrt 142350080 * Real.log 142350080 ≤
      (Real.log 2 - 69 / 100) * 142350080 := by
  have hratio : Real.log (142350080 / 141717600 : ℝ) ≤ 0.00445304 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.00445304) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog142350080 : Real.log 142350080 < (18.77379994 : ℝ) := by
    have heq : Real.log 142350080 =
        Real.log 141717600 + Real.log (142350080 / 141717600 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h141717600 := log141717600_upper
    linarith
  have hlog142350081 : Real.log 142350081 < (18.77379995 : ℝ) := by
    have hinc : Real.log 142350081 ≤
        Real.log 142350080 + 1 / 142350080 := by
      have heq : Real.log 142350081 =
          Real.log 142350080 + Real.log (142350081 / 142350080 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 142350081 / 142350080 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 142350080 < (11931.05528 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 142350080 * Real.log 142350080 <
      11931.05528 * 18.77379994 :=
    mul_lt_mul'' hsqrt hlog142350080 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdSixtyNineHundredths

#print axioms GppThresholdSixtyNineHundredths.threshold_142349879_killed
#print axioms GppThresholdSixtyNineHundredths.threshold_142350080

namespace GppThresholdSixtyNineHundredthsAll

theorem ratio_bound {n : ℝ} (hn : 142350080 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 25 / 10000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 142350080 < 18.76934691 + 0.03 := by
    have hanchor := GppThresholdSixtyNineHundredths.log141717600_upper
    have hdiff : Real.log 142350080 ≤ Real.log 141717600 + 0.03 := by
      by_cases hle : (142350080 : ℝ) ≤ 141717600
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 142350080 =
            Real.log 141717600 + Real.log (142350080 / 141717600 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 142350080 / 141717600 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (11931 : ℝ) ≤ Real.sqrt 142350080 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 142350080 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 69 / 100) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 69 / 100) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 142350081 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt11931 : (11931 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt11931, hsqrt]
  have ha : (0.003 : ℝ) < Real.log 2 - 69 / 100 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (142350080 + k + 1) +
        2 * Real.sqrt (142350080 + k) * Real.log (142350080 + k) ≤
        (Real.log 2 - 69 / 100) * (142350080 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdSixtyNineHundredths.threshold_142350080
  | succ k ih =>
      have hstep := threshold_step (n := 142350080 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (69 / 100) * Real.sqrt (142350080 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (142350080 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (142350080 + k),
      2 ≤ p ∧ p ≤ (142350080 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (142350080 + k),
        Real.log p = Chebyshev.theta (142350080 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (142350080 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (69 / 100 : ℝ) * (142350080 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (142350080 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (142350080 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdSixtyNineHundredthsAll

#print axioms GppThresholdSixtyNineHundredthsAll.threshold_all
#print axioms GppThresholdSixtyNineHundredthsAll.concrete_separation

namespace GppThresholdElevenSixteenths

theorem log38263752_lower : (17.46001358 : ℝ) < Real.log 38263752 := by
  have hdecomp : Real.log 38263752 =
      3 * Real.log 2 + 14 * Real.log 3 := by
    rw [show (38263752 : ℝ) = 2^3 * 3^14 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  linarith

theorem log38263752_upper : Real.log 38263752 < (17.46001359 : ℝ) := by
  have hdecomp : Real.log 38263752 =
      3 * Real.log 2 + 14 * Real.log 3 := by
    rw [show (38263752 : ℝ) = 2^3 * 3^14 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hdecomp]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem threshold_38240711_killed :
    ¬ Real.log 38240712 + 2 * Real.sqrt 38240711 * Real.log 38240711 ≤
      (Real.log 2 - 11 / 16) * 38240711 := by
  intro h
  have hratio : Real.log (38263752 / 38240711 : ℝ) ≤ 0.0006024 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hbound := Real.sum_le_exp_of_nonneg
      (x := 0.0006024) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog38240711 : (17.45941118 : ℝ) < Real.log 38240711 := by
    have heq : Real.log 38240711 =
        Real.log 38263752 - Real.log (38263752 / 38240711 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h38263752 := log38263752_lower
    linarith
  have hlog38240712 : Real.log 38240711 < Real.log 38240712 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (6183.90742 : ℝ) < Real.sqrt 38240711 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (6183.90742 : ℝ) * 17.45941118 <
      Real.sqrt 38240711 * Real.log 38240711 :=
    mul_lt_mul'' hsqrt hlog38240711 (by norm_num) (by positivity)
  have hlog2 := Real.log_two_lt_d9
  linarith

theorem threshold_38240732 :
    Real.log 38240733 + 2 * Real.sqrt 38240732 * Real.log 38240732 ≤
      (Real.log 2 - 11 / 16) * 38240732 := by
  have hratio : (0.0006015 : ℝ) <
      Real.log (38263752 / 38240732 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hbound := Real.exp_bound' (x := 0.0006015)
      (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound ⊢
    linarith
  have hlog38240732 : Real.log 38240732 < (17.45941209 : ℝ) := by
    have heq : Real.log 38240732 =
        Real.log 38263752 - Real.log (38263752 / 38240732 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    have h38263752 := log38263752_upper
    linarith
  have hlog38240733 : Real.log 38240733 < (17.45941212 : ℝ) := by
    have hinc : Real.log 38240733 ≤
        Real.log 38240732 + 1 / 38240732 := by
      have heq : Real.log 38240733 =
          Real.log 38240732 + Real.log (38240733 / 38240732 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 38240733 / 38240732 by norm_num)
      rw [heq]
      norm_num at hle ⊢
      linarith
    linarith
  have hsqrt : Real.sqrt 38240732 < (6183.90913 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.sqrt 38240732 * Real.log 38240732 <
      6183.90913 * 17.45941209 :=
    mul_lt_mul'' hsqrt hlog38240732 (by norm_num)
      (Real.log_pos (by norm_num)).le
  have hlog2 := Real.log_two_gt_d9
  linarith

end GppThresholdElevenSixteenths

#print axioms GppThresholdElevenSixteenths.threshold_38240711_killed
#print axioms GppThresholdElevenSixteenths.threshold_38240732

namespace GppThresholdElevenSixteenthsAll

theorem ratio_bound {n : ℝ} (hn : 38240732 ≤ n) :
    (Real.log n + 2) / Real.sqrt n ≤ 45 / 10000 := by
  apply GppRatioAntitone.ratio_le_of_le (by norm_num) hn
  have hlog : Real.log 38240732 < 17.46001359 + 0.03 := by
    have hanchor := GppThresholdElevenSixteenths.log38263752_upper
    have hdiff : Real.log 38240732 ≤ Real.log 38263752 + 0.03 := by
      by_cases hle : (38240732 : ℝ) ≤ 38263752
      · have := Real.log_le_log (by norm_num) hle
        linarith
      · have heq : Real.log 38240732 =
            Real.log 38263752 + Real.log (38240732 / 38263752 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle2 := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 38240732 / 38263752 by norm_num)
        rw [heq]
        norm_num at hle2 ⊢
        linarith
    linarith
  have hsqrt : (6183 : ℝ) ≤ Real.sqrt 38240732 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [hlog, hsqrt]

theorem threshold_step {n : ℝ} (hn : 38240732 ≤ n)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - 11 / 16) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - 11 / 16) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hratio := ratio_bound hn
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  have hsmall1 : 1 / (n + 1) ≤ 1 / 38240733 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsqrt6183 : (6183 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    nlinarith
  have hsmall2 : 1 / (n * Real.sqrt n) ≤ 1 / 1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hn, hsqrt6183, hsqrt]
  have ha : (0.005 : ℝ) < Real.log 2 - 11 / 16 := by
    have h2 := Real.log_two_gt_d9
    linarith
  rw [hexpand] at hprod
  linarith

theorem threshold_all (k : ℕ) :
    Real.log (38240732 + k + 1) +
        2 * Real.sqrt (38240732 + k) * Real.log (38240732 + k) ≤
        (Real.log 2 - 11 / 16) * (38240732 + k) := by
  induction k with
  | zero =>
      norm_num
      exact GppThresholdElevenSixteenths.threshold_38240732
  | succ k ih =>
      have hstep := threshold_step (n := 38240732 + k)
        (by positivity) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * (11 / 16) * Real.sqrt (38240732 + k) *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (38240732 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (38240732 + k),
      2 ≤ p ∧ p ≤ (38240732 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (38240732 + k),
        Real.log p = Chebyshev.theta (38240732 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (38240732 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : (11 / 16 : ℝ) * (38240732 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (38240732 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (38240732 + k)
    have hthreshold := threshold_all k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdElevenSixteenthsAll

#print axioms GppThresholdElevenSixteenthsAll.threshold_all
#print axioms GppThresholdElevenSixteenthsAll.concrete_separation

namespace GppThresholdLimit

theorem threshold_step {c n a : ℝ} (hn : 8 ≤ n)
    (hratio : (Real.log n + 2) / Real.sqrt n ≤ a)
    (hsmall : a + 1 / (n + 1) + 1 / (n * Real.sqrt n) ≤
      Real.log 2 - c)
    (hthreshold : Real.log (n + 1) +
        2 * Real.sqrt n * Real.log n ≤
        (Real.log 2 - c) * n) :
    Real.log (n + 2) +
        2 * Real.sqrt (n + 1) * Real.log (n + 1) ≤
        (Real.log 2 - c) * (n + 1) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hloginc : Real.log (n + 2) ≤
      Real.log (n + 1) + 1 / (n + 1) := by
    have heq : Real.log (n + 2) =
        Real.log (n + 1) + Real.log ((n + 2) / (n + 1)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
      ring
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    rw [heq]
    have hfrac : (n + 2) / (n + 1) - 1 = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  have hlogn1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have heq : Real.log (n + 1) =
        Real.log n + Real.log ((n + 1) / n) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [heq]
    have hfrac : (n + 1) / n - 1 = 1 / n := by field_simp
    linarith
  have hsqrtn1 : Real.sqrt (n + 1) ≤
      Real.sqrt n + 1 / (2 * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (Real.sqrt n + 1 / (2 * Real.sqrt n))^2 =
        n + 1 + 1 / (4 * n) := by
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring
    rw [hsq]
    positivity
  have hprod : Real.sqrt (n + 1) * Real.log (n + 1) ≤
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
        (Real.log n + 1 / n) :=
    mul_le_mul hsqrtn1 hlogn1 (by positivity) (by positivity)
  have hexpand :
      (Real.sqrt n + 1 / (2 * Real.sqrt n)) *
          (Real.log n + 1 / n) =
        Real.sqrt n * Real.log n +
          (Real.log n + 2) / (2 * Real.sqrt n) +
          1 / (2 * n * Real.sqrt n) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  rw [hexpand] at hprod
  linarith


theorem threshold_all_of_base {c a : ℝ} {N0 : ℕ} (hN0 : 8 ≤ N0)
    (hbase : Real.log (N0 + 1) +
        2 * Real.sqrt N0 * Real.log N0 ≤
        (Real.log 2 - c) * N0)
    (hratio : ∀ n : ℝ, N0 ≤ n →
      (Real.log n + 2) / Real.sqrt n ≤ a)
    (hsmall : ∀ n : ℝ, N0 ≤ n →
      a + 1 / (n + 1) + 1 / (n * Real.sqrt n) ≤
        Real.log 2 - c) (k : ℕ) :
    Real.log (N0 + k + 1) +
        2 * Real.sqrt (N0 + k) * Real.log (N0 + k) ≤
        (Real.log 2 - c) * (N0 + k) := by
  induction k with
  | zero =>
      norm_num
      exact hbase
  | succ k ih =>
      have hn : (8 : ℝ) ≤ N0 + k := by
        have h8 : (8 : ℝ) ≤ N0 := by exact_mod_cast hN0
        positivity
      have hstep := threshold_step hn
        (hratio _ (by positivity)) (hsmall _ (by positivity)) ih
      push_cast at hstep ⊢
      convert hstep using 2 <;> ring

theorem concrete_separation_of_base {c a : ℝ} {N0 : ℕ}
    (hc : 0 ≤ c) (hN0 : 8 ≤ N0)
    (hbase : Real.log (N0 + 1) +
        2 * Real.sqrt N0 * Real.log N0 ≤
        (Real.log 2 - c) * N0)
    (hratio : ∀ n : ℝ, N0 ≤ n →
      (Real.log n + 2) / Real.sqrt n ≤ a)
    (hsmall : ∀ n : ℝ, N0 ≤ n →
      a + 1 / (n + 1) + 1 / (n * Real.sqrt n) ≤
        Real.log 2 - c) (k : ℕ) (σ : ℝ) :
    2 * Real.log 2 * c * Real.sqrt (N0 + k) * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  have hs : ∀ p ∈ GppConcreteSeparation.primeRealSet (N0 + k),
      2 ≤ p ∧ p ≤ (N0 + k : ℕ) := by
    intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    constructor
    · exact_mod_cast Nat.two_le_of_mem_primesLE hq
    · exact_mod_cast Nat.le_of_mem_primesLE hq
  have hsum : ∑ p ∈ GppConcreteSeparation.primeRealSet (N0 + k),
        Real.log p = Chebyshev.theta (N0 + k) := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · exact (Chebyshev.theta_eq_sum_primesLE_log (N0 + k)).symm
    · intro a _ b _ hab
      exact_mod_cast hab
  have hθ : c * (N0 + k) ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet (N0 + k),
        Real.log p := by
    rw [hsum]
    have hcheb := Chebyshev.theta_ge (N0 + k)
    have hthreshold := threshold_all_of_base hN0 hbase hratio hsmall k
    push_cast at hcheb hthreshold ⊢
    linarith
  have hslope := GppSharpSeparation.slope_sum_ge_two
    hs (by positivity) hθ
  exact GppSeparationAssembly.abs_separation
    (fun p hp => by linarith [(hs p hp).1]) hslope (by positivity)

end GppThresholdLimit

#print axioms GppThresholdLimit.threshold_step
#print axioms GppThresholdLimit.concrete_separation_of_base

open Filter Topology Asymptotics

namespace GppThresholdEventual

theorem tendsto_ratio_zero :
    Tendsto (fun n : ℝ => (Real.log n + 2) / Real.sqrt n)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℝ => Real.log n / Real.sqrt n)
      atTop (𝓝 0) := by
    have hcomp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      Real.tendsto_sqrt_atTop
    have heq : (fun n : ℝ => Real.log n / Real.sqrt n) =ᶠ[atTop]
        fun n : ℝ => 2 * (Real.log (Real.sqrt n) / Real.sqrt n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.log_sqrt hn.le]
      field_simp
      ring
    exact Tendsto.congr' heq (by simpa using hcomp.const_mul 2)
  have htwo : Tendsto (fun n : ℝ => 2 / Real.sqrt n)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hsum := hlog.add htwo
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem exists_separation {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < Real.log 2) :
    ∃ N0 : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      2 * Real.log 2 * c * Real.sqrt (N0 + k) * |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  set ε := Real.log 2 - c with hεdef
  have hε : 0 < ε := by linarith
  have hratio_eventually :
      ∀ᶠ n : ℝ in atTop, (Real.log n + 2) / Real.sqrt n < ε / 3 :=
    tendsto_ratio_zero.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.1 hratio_eventually
  obtain ⟨N0, hN0R, hN08, hN0ε⟩ :
      ∃ N0 : ℕ, R ≤ N0 ∧ 8 ≤ N0 ∧ 3 / ε ≤ N0 := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max R (max 8 (3 / ε)))
    exact ⟨N0, le_trans (le_max_left _ _) hN0.le,
      by exact_mod_cast le_trans (le_max_of_le_right (le_max_left _ _)) hN0.le,
      le_trans (le_max_of_le_right (le_max_right _ _)) hN0.le⟩
  refine ⟨N0, fun k σ => ?_⟩
  apply GppThresholdLimit.concrete_separation_of_base hc0 hN08 _ _ _ k σ
  · -- base threshold at N0
    have hn : (8 : ℝ) ≤ N0 := by exact_mod_cast hN08
    have hnpos : (0 : ℝ) < N0 := by linarith
    have hratio := hR N0 hN0R
    have hsqrtpos : 0 < Real.sqrt (N0 : ℝ) :=
      Real.sqrt_pos.2 hnpos
    have hlogn1 : Real.log (N0 + 1 : ℝ) ≤ Real.log N0 + 1 := by
      have heq : Real.log (N0 + 1 : ℝ) =
          Real.log N0 + Real.log ((N0 + 1) / N0 : ℝ) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have hle := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (N0 + 1) / N0 by positivity)
      rw [heq]
      have hfrac : (N0 + 1 : ℝ) / N0 - 1 = 1 / N0 := by
        field_simp
      have h1 : (1 : ℝ) / N0 ≤ 1 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact_mod_cast hN08
      linarith
    have hsqrt_le : Real.sqrt (N0 : ℝ) ≤ N0 := by
      rw [Real.sqrt_le_left hnpos.le]
      nlinarith
    have hratio' : Real.log N0 + 2 < ε / 3 * Real.sqrt N0 := by
      rwa [div_lt_iff₀ hsqrtpos] at hratio
    nlinarith [hratio', hlogn1, hsqrt_le, hsqrtpos, hε,
      Real.sqrt_nonneg (N0 : ℝ)]
  · intro n hn
    exact (hR n (le_trans hN0R hn)).le
  · intro n hn
    have hn8 : (8 : ℝ) ≤ n := by
      have h8 : (8 : ℝ) ≤ N0 := by exact_mod_cast hN08
      linarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]
      linarith
    have hsmall1 : 1 / (n + 1) ≤ ε / 3 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < n + 1)]
      have h3 : (3 : ℝ) / ε ≤ n := le_trans hN0ε hn
      have hε' : (0 : ℝ) < ε / 3 := by linarith
      rw [div_le_iff₀ hε] at h3
      nlinarith
    have hsmall2 : 1 / (n * Real.sqrt n) ≤ ε / 3 := by
      have hle : 1 / (n * Real.sqrt n) ≤ 1 / (n + 1) := by
        apply one_div_le_one_div_of_le (by linarith)
        nlinarith [hsqrt1, hnpos]
      linarith
    linarith

end GppThresholdEventual

#print axioms GppThresholdEventual.tendsto_ratio_zero
#print axioms GppThresholdEventual.exists_separation

namespace GppSlopeInterval

theorem slope_sum_ge_of_interval {s t : Finset ℝ} {m L d : ℝ}
    (ht : t ⊆ s) (hm : 0 < m)
    (hlog : ∀ p ∈ t, L ≤ Real.log p)
    (hp : ∀ p ∈ t, p ≤ m)
    (hpos : ∀ p ∈ s, 0 ≤ GppCentreSeparation.slopeCoeff p)
    (hsum : d * m ≤ ∑ p ∈ t, Real.log p) :
    2 * L * d * Real.sqrt m ≤
      ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := by
  have hsub : ∑ p ∈ t, GppCentreSeparation.slopeCoeff p ≤
      ∑ p ∈ s, GppCentreSeparation.slopeCoeff p :=
    Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun p hp _ => hpos p hp)
  have hterm : ∀ p ∈ t,
      2 * L / Real.sqrt m * Real.log p ≤
        GppCentreSeparation.slopeCoeff p := by
    intro p hp
    unfold GppCentreSeparation.slopeCoeff
    have hsqrtpos : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
    have hsqrtp : Real.sqrt p ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (hp p hp)
    have hlogp : 0 ≤ Real.log p := by
      have := hlog p hp
      linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
    by_cases hL : 0 ≤ L
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ hsqrtpos
        (Real.sqrt_pos.2 (by
          by_contra hcon
          push_neg at hcon
          have : Real.log p ≤ 0 :=
            Real.log_nonpos (by linarith) hcon
          linarith))]
      nlinarith [hlog p hp, hsqrtp, hlogp, hL,
        Real.sqrt_nonneg p, Real.sqrt_nonneg m]
    · have hleft : 2 * L / Real.sqrt m * Real.log p ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg _ hlogp
        apply div_nonpos_of_nonpos_of_nonneg _ hsqrtpos.le
        linarith
      have hright : 0 ≤ 2 * (Real.log p)^2 / Real.sqrt p := by
        positivity
      linarith
  have hsumt : 2 * L / Real.sqrt m * (d * m) ≤
      ∑ p ∈ t, GppCentreSeparation.slopeCoeff p := by
    calc 2 * L / Real.sqrt m * (d * m)
        ≤ 2 * L / Real.sqrt m * ∑ p ∈ t, Real.log p := by
          by_cases hL : 0 ≤ L
          · gcongr
          · have hsumpos : 0 ≤ ∑ p ∈ t, Real.log p :=
              Finset.sum_nonneg (fun p hp => by
                have := hlog p hp
                linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)])
            nlinarith [hsum, hsumpos, Real.sqrt_pos.2 hm]
      _ = ∑ p ∈ t, 2 * L / Real.sqrt m * Real.log p := by
          rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ t, GppCentreSeparation.slopeCoeff p :=
          Finset.sum_le_sum hterm
  have heq : 2 * L / Real.sqrt m * (d * m) =
      2 * L * d * Real.sqrt m := by
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  linarith

theorem separation_of_interval {s t : Finset ℝ} {m L d K : ℝ}
    (ht : t ⊆ s) (hm : 0 < m)
    (hlog : ∀ p ∈ t, L ≤ Real.log p)
    (hp : ∀ p ∈ t, p ≤ m)
    (hs : ∀ p ∈ s, 2 ≤ p)
    (hsum : d * m ≤ ∑ p ∈ t, Real.log p)
    (hK : K ≤ 2 * L * d) (σ : ℝ) :
    K * Real.sqrt m * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference s σ| := by
  have hpos : ∀ p ∈ s, 0 ≤ GppCentreSeparation.slopeCoeff p := by
    intro p hp
    unfold GppCentreSeparation.slopeCoeff
    positivity
  have hslope := slope_sum_ge_of_interval ht hm hlog hp hpos hsum
  apply GppSeparationAssembly.abs_separation hs _ _
  · calc K * Real.sqrt m ≤ 2 * L * d * Real.sqrt m := by
          gcongr
          exact Real.sqrt_nonneg m
      _ ≤ ∑ p ∈ s, GppCentreSeparation.slopeCoeff p := hslope
  · positivity

end GppSlopeInterval

#print axioms GppSlopeInterval.slope_sum_ge_of_interval
#print axioms GppSlopeInterval.separation_of_interval

namespace GppThetaInterval

theorem theta_ge_sixty_nine {m : ℕ} (hm : 142350080 ≤ m) :
    (69 / 100 : ℝ) * m ≤ Chebyshev.theta m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 142350080 + k :=
    ⟨m - 142350080, by omega⟩
  have hcheb := Chebyshev.theta_ge (142350080 + k)
  have hthreshold :=
    GppThresholdSixtyNineHundredthsAll.threshold_all k
  push_cast at hcheb hthreshold ⊢
  linarith

theorem interval_log_sum_ge {m : ℕ} (hm : 142350080 ≤ m) :
    (1 / 3 : ℝ) * m ≤
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 4 < q)).image Nat.cast,
        Real.log p := by
  have hsum_image :
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 4 < q)).image Nat.cast,
          Real.log p =
        ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 4 < q), Real.log q := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact_mod_cast hab
  rw [hsum_image]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE m) (fun q : ℕ => (m : ℝ) / 4 < q)
    (fun q : ℕ => Real.log q)
  have htheta : ∑ q ∈ Nat.primesLE m, Real.log q =
      Chebyshev.theta m :=
    (Chebyshev.theta_eq_sum_primesLE_log m).symm
  have hlow_le :
      ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => ¬ (m : ℝ) / 4 < q), Real.log q ≤
        Chebyshev.theta (m / 4) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hqprime, hqle⟩ := hq
      rw [Nat.mem_primesLE] at hqprime ⊢
      refine ⟨?_, hqprime.2⟩
      have hqle' : (q : ℝ) ≤ m / 4 := by
        push_neg at hqle
        exact hqle
      have : q ≤ m / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
        have hcast : ((q * 4 : ℕ) : ℝ) ≤ m := by
          push_cast
          linarith
        exact_mod_cast hcast
      exact this
    · intro q hq _
      rw [Nat.mem_primesLE] at hq
      exact Real.log_nonneg (by exact_mod_cast hq.2.two_le)
  have htheta_low : Chebyshev.theta (m / 4) ≤
      Real.log 4 * (m / 4 : ℕ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have htheta_m := theta_ge_sixty_nine hm
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  have hdiv : ((m / 4 : ℕ) : ℝ) ≤ m / 4 := by
    exact_mod_cast Nat.div_le_self m 4 |>.trans_eq (by norm_num)
  nlinarith [hsplit, htheta, hlow_le, htheta_low, hlog4, hlog2,
    htheta_m, hmpos, hdiv, Real.log_pos (show (1:ℝ) < 4 by norm_num)]

theorem exists_separation_K (K : ℝ) :
    ∃ N0 : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      K * Real.sqrt (N0 + k) * |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  obtain ⟨N0, hN0big, hN0exp⟩ :
      ∃ N0 : ℕ, 142350080 ≤ N0 ∧
        Real.exp (3 * K / 2 + Real.log 4) < N0 := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt
      (max 142350080 (Real.exp (3 * K / 2 + Real.log 4)))
    exact ⟨N0, by exact_mod_cast le_trans (le_max_left _ _) hN0.le,
      lt_of_le_of_lt (le_max_right _ _) hN0⟩
  refine ⟨N0, fun k σ => ?_⟩
  set m := N0 + k with hmdef
  have hm : 142350080 ≤ m := le_trans hN0big (Nat.le_add_right _ _)
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  apply GppSlopeInterval.separation_of_interval
    (s := GppConcreteSeparation.primeRealSet m)
    (t := ((Nat.primesLE m).filter
      (fun q : ℕ => (m : ℝ) / 4 < q)).image Nat.cast)
    (L := Real.log m - Real.log 4) (d := 1 / 3) hmpos _ _ _ _
    (interval_log_sum_ge hm) _ σ
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    unfold GppConcreteSeparation.primeRealSet
    exact Finset.mem_image.2 ⟨q, hq, rfl⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨-, hqgt⟩, rfl⟩ := hp
    have hlogq : Real.log (m / 4 : ℝ) ≤ Real.log q :=
      Real.log_le_log (by positivity) hqgt.le
    have heq : Real.log (m / 4 : ℝ) =
        Real.log m - Real.log 4 :=
      Real.log_div (ne_of_gt hmpos) (by norm_num)
    linarith
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    exact_mod_cast Nat.le_of_mem_primesLE hq
  · intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact_mod_cast Nat.two_le_of_mem_primesLE hq
  · have hlogm : 3 * K / 2 + Real.log 4 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt hmpos]
      calc Real.exp (3 * K / 2 + Real.log 4) < N0 := hN0exp
        _ ≤ m := by exact_mod_cast Nat.le_add_right _ _
    linarith

end GppThetaInterval

#print axioms GppThetaInterval.interval_log_sum_ge
#print axioms GppThetaInterval.exists_separation_K

namespace GppThetaInterval16

theorem interval16_log_sum_ge {m : ℕ} (hm : 142350080 ≤ m) :
    (3 / 5 : ℝ) * m ≤
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 16 < q)).image Nat.cast,
        Real.log p := by
  have hsum_image :
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 16 < q)).image Nat.cast,
          Real.log p =
        ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / 16 < q), Real.log q := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact_mod_cast hab
  rw [hsum_image]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE m) (fun q : ℕ => (m : ℝ) / 16 < q)
    (fun q : ℕ => Real.log q)
  have htheta : ∑ q ∈ Nat.primesLE m, Real.log q =
      Chebyshev.theta m :=
    (Chebyshev.theta_eq_sum_primesLE_log m).symm
  have hlow_le :
      ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => ¬ (m : ℝ) / 16 < q), Real.log q ≤
        Chebyshev.theta (m / 16) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hqprime, hqle⟩ := hq
      rw [Nat.mem_primesLE] at hqprime ⊢
      refine ⟨?_, hqprime.2⟩
      have hqle' : (q : ℝ) ≤ m / 16 := by
        push_neg at hqle
        exact hqle
      have : q ≤ m / 16 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 16)]
        have hcast : ((q * 16 : ℕ) : ℝ) ≤ m := by
          push_cast
          linarith
        exact_mod_cast hcast
      exact this
    · intro q hq _
      rw [Nat.mem_primesLE] at hq
      exact Real.log_nonneg (by exact_mod_cast hq.2.two_le)
  have htheta_low : Chebyshev.theta (m / 16) ≤
      Real.log 4 * (m / 16 : ℕ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have htheta_m := GppThetaInterval.theta_ge_sixty_nine hm
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  have hdiv : ((m / 16 : ℕ) : ℝ) ≤ m / 16 := by
    exact_mod_cast Nat.div_le_self m 16 |>.trans_eq (by norm_num)
  nlinarith [hsplit, htheta, hlow_le, htheta_low, hlog4, hlog2,
    htheta_m, hmpos, hdiv, Real.log_pos (show (1:ℝ) < 4 by norm_num)]


theorem separation_log {m : ℕ} (hm : 142350080 ≤ m) (σ : ℝ) :
    (6 / 5) * (Real.log m - Real.log 16) * Real.sqrt m *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  apply GppSlopeInterval.separation_of_interval
    (s := GppConcreteSeparation.primeRealSet m)
    (t := ((Nat.primesLE m).filter
      (fun q : ℕ => (m : ℝ) / 16 < q)).image Nat.cast)
    (L := Real.log m - Real.log 16) (d := 3 / 5) hmpos _ _ _ _
    (interval16_log_sum_ge hm) _ σ
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    unfold GppConcreteSeparation.primeRealSet
    exact Finset.mem_image.2 ⟨q, hq, rfl⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨-, hqgt⟩, rfl⟩ := hp
    have hlogq : Real.log (m / 16 : ℝ) ≤ Real.log q :=
      Real.log_le_log (by positivity) hqgt.le
    have heq : Real.log (m / 16 : ℝ) =
        Real.log m - Real.log 16 :=
      Real.log_div (ne_of_gt hmpos) (by norm_num)
    linarith
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    exact_mod_cast Nat.le_of_mem_primesLE hq
  · intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact_mod_cast Nat.two_le_of_mem_primesLE hq
  · ring_nf
    exact le_refl _

end GppThetaInterval16

#print axioms GppThetaInterval16.interval16_log_sum_ge
#print axioms GppThetaInterval16.separation_log

namespace GppThetaIntervalDivisor

theorem interval_divisor_log_sum_ge {m D : ℕ}
    (hm : 142350080 ≤ m) (hD : 0 < D) :
    (69 / 100 - Real.log 4 / D : ℝ) * m ≤
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast,
        Real.log p := by
  have hsum_image :
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast,
          Real.log p =
        ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q), Real.log q := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact_mod_cast hab
  rw [hsum_image]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE m) (fun q : ℕ => (m : ℝ) / D < q)
    (fun q : ℕ => Real.log q)
  have htheta : ∑ q ∈ Nat.primesLE m, Real.log q =
      Chebyshev.theta m :=
    (Chebyshev.theta_eq_sum_primesLE_log m).symm
  have hlow_le :
      ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => ¬ (m : ℝ) / D < q), Real.log q ≤
        Chebyshev.theta (m / D) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hqprime, hqle⟩ := hq
      rw [Nat.mem_primesLE] at hqprime ⊢
      refine ⟨?_, hqprime.2⟩
      have hqle' : (q : ℝ) ≤ m / D := by
        push_neg at hqle
        exact hqle
      have : q ≤ m / D := by
        rw [Nat.le_div_iff_mul_le hD]
        have hcast : ((q * D : ℕ) : ℝ) ≤ m := by
          push_cast
          linarith
        exact_mod_cast hcast
      exact this
    · intro q hq _
      rw [Nat.mem_primesLE] at hq
      exact Real.log_nonneg (by exact_mod_cast hq.2.two_le)
  have htheta_low : Chebyshev.theta (m / D) ≤
      Real.log 4 * (m / D : ℕ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have htheta_m := GppThetaInterval.theta_ge_sixty_nine hm
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  have hdiv : ((m / D : ℕ) : ℝ) ≤ m / D := Nat.cast_div_le
  nlinarith [hsplit, htheta, hlow_le, htheta_low, hlog4, hlog2,
    htheta_m, hmpos, hdiv, Real.log_pos (show (1:ℝ) < 4 by norm_num)]




theorem separation_divisor {m D : ℕ} (hm : 142350080 ≤ m)
    (hD : 0 < D) (σ : ℝ) :
    2 * (69 / 100 - Real.log 4 / D) *
        (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  apply GppSlopeInterval.separation_of_interval
    (s := GppConcreteSeparation.primeRealSet m)
    (t := ((Nat.primesLE m).filter
      (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast)
    (L := Real.log m - Real.log D)
    (d := 69 / 100 - Real.log 4 / D) hmpos _ _ _ _
    (interval_divisor_log_sum_ge hm hD) _ σ
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    unfold GppConcreteSeparation.primeRealSet
    exact Finset.mem_image.2 ⟨q, hq, rfl⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨-, hqgt⟩, rfl⟩ := hp
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hlogq : Real.log (m / D : ℝ) ≤ Real.log q :=
      Real.log_le_log (by positivity) hqgt.le
    have heq : Real.log (m / D : ℝ) =
        Real.log m - Real.log D :=
      Real.log_div (ne_of_gt hmpos) (ne_of_gt hDpos)
    linarith
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    exact_mod_cast Nat.le_of_mem_primesLE hq
  · intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact_mod_cast Nat.two_le_of_mem_primesLE hq
  · ring_nf
    exact le_refl _

end GppThetaIntervalDivisor

#print axioms GppThetaIntervalDivisor.interval_divisor_log_sum_ge
#print axioms GppThetaIntervalDivisor.separation_divisor

namespace GppCoefficientLimit

theorem exists_coefficient {a : ℝ} (ha : a < 69 / 50) :
    ∃ D N0 : ℕ, 0 < D ∧ ∀ k : ℕ, ∀ σ : ℝ,
      a * (Real.log (N0 + k) - Real.log D) *
          Real.sqrt (N0 + k) * |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  have hgap : 0 < 69 / 50 - a := by linarith
  obtain ⟨D, hD⟩ := exists_nat_gt
    (2 * Real.log 4 / (69 / 50 - a))
  have hDpos : 0 < D := by
    by_contra hcon
    push_neg at hcon
    interval_cases D
    simp at hD
    have hlog4 : 0 < Real.log 4 :=
      Real.log_pos (by norm_num)
    positivity
  have hcoeff : a ≤ 2 * (69 / 100 - Real.log 4 / D) := by
    have hDpos' : (0 : ℝ) < D := by exact_mod_cast hDpos
    rw [div_lt_iff₀ hgap] at hD
    rw [le_sub_iff_add_le]
    rw [div_le_iff₀ hDpos']
    nlinarith [hD, Real.log_pos (show (1:ℝ) < 4 by norm_num)]
  refine ⟨D, max 142350080 D, hDpos, fun k σ => ?_⟩
  set m := max 142350080 D + k with hmdef
  have hm : 142350080 ≤ m :=
    le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hmD : D ≤ m :=
    le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  have hlogdiff : 0 ≤ Real.log m - Real.log D := by
    have hDpos' : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hle : Real.log D ≤ Real.log m :=
      Real.log_le_log hDpos' (by exact_mod_cast hmD)
    linarith
  have hsep := GppThetaIntervalDivisor.separation_divisor hm hDpos σ
  have hmul : a * (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| ≤
      2 * (69 / 100 - Real.log 4 / D) *
        (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| := by
    gcongr
    · positivity
    · exact hlogdiff
  exact le_trans hmul hsep

end GppCoefficientLimit

#print axioms GppCoefficientLimit.exists_coefficient

namespace GppSlopeAsymptotic

theorem antiderivative_deriv {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ => 4 * Real.sqrt t * (Real.log t - 2)) x =
      2 * Real.log x / Real.sqrt x := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt (ne_of_gt hx)
  have hlog : HasDerivAt (fun t : ℝ => Real.log t - 2)
      (1 / x) x := by
    simpa using (Real.hasDerivAt_log (ne_of_gt hx)).sub_const 2
  have hmul := (hsqrt.const_mul 4).mul hlog
  rw [hmul.deriv]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

theorem separation_of_slope_ge {m : ℕ} {a : ℝ}
    (hslope : a * Real.sqrt m * Real.log m ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p) (σ : ℝ) :
    a * Real.sqrt m * Real.log m * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  apply GppSeparationAssembly.abs_separation _ hslope _
  · intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact_mod_cast Nat.two_le_of_mem_primesLE hq
  · positivity

theorem exists_separation_of_slope_eventually {a : ℝ}
    (hslope : ∃ N0 : ℕ, ∀ k : ℕ,
      a * Real.sqrt (N0 + k) * Real.log (N0 + k) ≤
        ∑ p ∈ GppConcreteSeparation.primeRealSet (N0 + k),
          GppCentreSeparation.slopeCoeff p) :
    ∃ N0 : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N0 + k) * Real.log (N0 + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  obtain ⟨N0, hN0⟩ := hslope
  exact ⟨N0, fun k σ => separation_of_slope_ge (hN0 k) σ⟩

end GppSlopeAsymptotic

#print axioms GppSlopeAsymptotic.antiderivative_deriv
#print axioms GppSlopeAsymptotic.exists_separation_of_slope_eventually

namespace GppAlphaCoefficient

theorem interval_divisor_log_sum_ge_of_theta {m D : ℕ} {c : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (htheta : c * m ≤ Chebyshev.theta m) :
    (c - Real.log 4 / D : ℝ) * m ≤
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast,
        Real.log p := by
  have hsum_image :
      ∑ p ∈ ((Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast,
          Real.log p =
        ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => (m : ℝ) / D < q), Real.log q := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact_mod_cast hab
  rw [hsum_image]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Nat.primesLE m) (fun q : ℕ => (m : ℝ) / D < q)
    (fun q : ℕ => Real.log q)
  have htheta : ∑ q ∈ Nat.primesLE m, Real.log q =
      Chebyshev.theta m :=
    (Chebyshev.theta_eq_sum_primesLE_log m).symm
  have hlow_le :
      ∑ q ∈ (Nat.primesLE m).filter
          (fun q : ℕ => ¬ (m : ℝ) / D < q), Real.log q ≤
        Chebyshev.theta (m / D) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hqprime, hqle⟩ := hq
      rw [Nat.mem_primesLE] at hqprime ⊢
      refine ⟨?_, hqprime.2⟩
      have hqle' : (q : ℝ) ≤ m / D := by
        push_neg at hqle
        exact hqle
      have : q ≤ m / D := by
        rw [Nat.le_div_iff_mul_le hD]
        have hcast : ((q * D : ℕ) : ℝ) ≤ m := by
          push_cast
          linarith
        exact_mod_cast hcast
      exact this
    · intro q hq _
      rw [Nat.mem_primesLE] at hq
      exact Real.log_nonneg (by exact_mod_cast hq.2.two_le)
  have htheta_low : Chebyshev.theta (m / D) ≤
      Real.log 4 * (m / D : ℕ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have htheta_m := htheta
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : ((m / D : ℕ) : ℝ) ≤ m / D := Nat.cast_div_le
  nlinarith [hsplit, htheta, hlow_le, htheta_low, hlog4, hlog2,
    htheta_m, hmpos, hdiv, Real.log_pos (show (1:ℝ) < 4 by norm_num)]





theorem separation_divisor_of_theta {m D : ℕ} {c : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (htheta : c * m ≤ Chebyshev.theta m) (σ : ℝ) :
    2 * (c - Real.log 4 / D) *
        (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  apply GppSlopeInterval.separation_of_interval
    (s := GppConcreteSeparation.primeRealSet m)
    (t := ((Nat.primesLE m).filter
      (fun q : ℕ => (m : ℝ) / D < q)).image Nat.cast)
    (L := Real.log m - Real.log D)
    (d := c - Real.log 4 / D) hmpos _ _ _ _
    (interval_divisor_log_sum_ge_of_theta hm hD htheta) _ σ
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    unfold GppConcreteSeparation.primeRealSet
    exact Finset.mem_image.2 ⟨q, hq, rfl⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨-, hqgt⟩, rfl⟩ := hp
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hlogq : Real.log (m / D : ℝ) ≤ Real.log q :=
      Real.log_le_log (by positivity) hqgt.le
    have heq : Real.log (m / D : ℝ) =
        Real.log m - Real.log D :=
      Real.log_div (ne_of_gt hmpos) (ne_of_gt hDpos)
    linarith
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
    exact_mod_cast Nat.le_of_mem_primesLE hq
  · intro p hp
    unfold GppConcreteSeparation.primeRealSet at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact_mod_cast Nat.two_le_of_mem_primesLE hq
  · ring_nf
    exact le_refl _

end GppAlphaCoefficient

#print axioms GppAlphaCoefficient.interval_divisor_log_sum_ge_of_theta
#print axioms GppAlphaCoefficient.separation_divisor_of_theta

namespace GppThetaEventual

theorem theta_eventually {c : ℝ} (hc : c < Real.log 2) :
    ∃ N0 : ℕ, ∀ k : ℕ, c * (N0 + k) ≤ Chebyshev.theta (N0 + k) := by
  set ε := Real.log 2 - c with hεdef
  have hε : 0 < ε := by linarith
  have hratio_eventually :
      ∀ᶠ n : ℝ in atTop, (Real.log n + 2) / Real.sqrt n < ε / 3 :=
    GppThresholdEventual.tendsto_ratio_zero.eventually
      (gt_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hratio_eventually
  obtain ⟨N0, hN0R, hN08⟩ :
      ∃ N0 : ℕ, R ≤ N0 ∧ 8 ≤ N0 := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max R 8)
    exact ⟨N0, le_trans (le_max_left _ _) hN0.le,
      by exact_mod_cast le_trans (le_max_right _ _) hN0.le⟩
  refine ⟨N0, fun k => ?_⟩
  set m := N0 + k with hmdef
  have hm8 : (8 : ℝ) ≤ m := by
    have h8 : (8 : ℝ) ≤ N0 := by exact_mod_cast hN08
    have : (N0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hratio := hR m (le_trans hN0R (by exact_mod_cast Nat.le_add_right _ _))
  have hsqrtpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmpos
  have hlogm1 : Real.log (m + 1 : ℝ) ≤ Real.log m + 1 := by
    have heq : Real.log (m + 1 : ℝ) =
        Real.log m + Real.log ((m + 1) / m : ℝ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (m + 1) / m by positivity)
    rw [heq]
    have hfrac : (m + 1 : ℝ) / m - 1 = 1 / m := by field_simp
    have h1 : (1 : ℝ) / m ≤ 1 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ m := by
    rw [Real.sqrt_le_left hmpos.le]
    nlinarith
  have hratio' : Real.log m + 2 < ε / 3 * Real.sqrt m := by
    rwa [div_lt_iff₀ hsqrtpos] at hratio
  have hthreshold : Real.log (m + 1) +
      2 * Real.sqrt m * Real.log m ≤ (Real.log 2 - c) * m := by
    nlinarith [hratio', hlogm1, hsqrt_le, hsqrtpos, hε,
      Real.sqrt_nonneg (m : ℝ)]
  have hcheb := Chebyshev.theta_ge m
  push_cast at hcheb hthreshold ⊢
  linarith

theorem exists_alpha_coefficient {a : ℝ} (ha : a < 2 * Real.log 2) :
    ∃ D N0 : ℕ, 0 < D ∧ ∀ k : ℕ, ∀ σ : ℝ,
      a * (Real.log (N0 + k) - Real.log D) *
          Real.sqrt (N0 + k) * |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  set c := (a / 2 + Real.log 2) / 2 with hcdef
  have hc : c < Real.log 2 := by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  have hac : a < 2 * c := by linarith
  obtain ⟨Nθ, hθ⟩ := theta_eventually hc
  have hgap : 0 < 2 * c - a := by linarith
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * Real.log 4 / (2 * c - a))
  have hDpos : 0 < D := by
    by_contra hcon
    push_neg at hcon
    interval_cases D
    simp at hD
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hcoeff : a ≤ 2 * (c - Real.log 4 / D) := by
    have hDpos' : (0 : ℝ) < D := by exact_mod_cast hDpos
    rw [div_lt_iff₀ hgap] at hD
    rw [le_sub_iff_add_le, div_le_iff₀ hDpos']
    nlinarith [hD, Real.log_pos (show (1:ℝ) < 4 by norm_num)]
  refine ⟨D, max Nθ D, hDpos, fun k σ => ?_⟩
  set m := max Nθ D + k with hmdef
  have hmpos : 0 < m := by
    have : 0 < max Nθ D := lt_of_lt_of_le hDpos (le_max_right _ _)
    omega
  have hmD : D ≤ m :=
    le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  have htheta : c * m ≤ Chebyshev.theta m := by
    obtain ⟨j, hj⟩ : ∃ j, m = Nθ + j :=
      ⟨m - Nθ, by
        have : Nθ ≤ m :=
          le_trans (le_max_left _ _) (Nat.le_add_right _ _)
        omega⟩
    rw [hj]
    exact hθ j
  have hlogdiff : 0 ≤ Real.log m - Real.log D := by
    have hDpos' : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hle : Real.log D ≤ Real.log m :=
      Real.log_le_log hDpos' (by exact_mod_cast hmD)
    linarith
  have hsep := GppAlphaCoefficient.separation_divisor_of_theta
    hmpos hDpos htheta σ
  have hmul : a * (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| ≤
      2 * (c - Real.log 4 / D) *
        (Real.log m - Real.log D) * Real.sqrt m *
        |σ - 1 / 2| := by
    gcongr
    · positivity
    · exact hlogdiff
  exact le_trans hmul hsep

end GppThetaEventual

#print axioms GppThetaEventual.theta_eventually
#print axioms GppThetaEventual.exists_alpha_coefficient

namespace GppPartialSummation

noncomputable def slopeWeight (x : ℝ) : ℝ :=
  2 * Real.log x / Real.sqrt x

theorem slopeWeight_antitoneOn :
    AntitoneOn slopeWeight (Set.Ici (Real.exp 2)) := by
  intro x hx y hy hxy
  unfold slopeWeight
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy
  have hlogx : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx
  have hcoeff := GppPeakAssembly.coeff_antitoneOn hx hy hxy
  unfold GppPrimeCoefficients.primeCoeff at hcoeff
  exact hcoeff

theorem separation_of_lambda_excess {m : ℕ} {a E C : ℝ}
    (hlambda : a * Real.sqrt m * Real.log m + E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p + C)
    (hC : C ≤ E) (σ : ℝ) :
    a * Real.sqrt m * Real.log m * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  apply GppSlopeAsymptotic.separation_of_slope_ge _ σ
  linarith

theorem coefficient_four_mul_of_theta {c a : ℝ}
    (ha : a < 4 * c) :
    ∃ ε : ℝ, 0 < ε ∧ a + ε < 4 * c :=
  ⟨(4 * c - a) / 2, by linarith, by linarith⟩

end GppPartialSummation

#print axioms GppPartialSummation.slopeWeight_antitoneOn
#print axioms GppPartialSummation.separation_of_lambda_excess

namespace GppAbelTheta

theorem slopeWeight_deriv {x : ℝ} (hx : 0 < x) :
    deriv GppPartialSummation.slopeWeight x =
      (2 - Real.log x) / (x * Real.sqrt x) := by
  unfold GppPartialSummation.slopeWeight
  have hlog : HasDerivAt (fun t : ℝ => 2 * Real.log t)
      (2 / x) x := by
    simpa using (Real.hasDerivAt_log (ne_of_gt hx)).const_mul 2
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt (ne_of_gt hx)
  have hdiv := hlog.div hsqrt (Real.sqrt_ne_zero'.2 hx)
  rw [hdiv.deriv]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

theorem slopeWeight_deriv_nonpos {x : ℝ}
    (hx : Real.exp 2 ≤ x) :
    deriv GppPartialSummation.slopeWeight x ≤ 0 := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  rw [slopeWeight_deriv hxpos]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hlog : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx
  linarith

theorem slope_ge_of_abel {m : ℕ} {c a E : ℝ}
    (habel : c * (4 * Real.sqrt m * (Real.log m - 2)) - E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p)
    (ha : a * Real.sqrt m * Real.log m ≤
      c * (4 * Real.sqrt m * (Real.log m - 2)) - E) (σ : ℝ) :
    a * Real.sqrt m * Real.log m * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| :=
  GppSlopeAsymptotic.separation_of_slope_ge (le_trans ha habel) σ

end GppAbelTheta

#print axioms GppAbelTheta.slopeWeight_deriv
#print axioms GppAbelTheta.slope_ge_of_abel

namespace GppAbelIdentification

noncomputable def primeLogCoeff (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

theorem sum_primeLogCoeff (m : ℕ) :
    ∑ n ∈ Finset.Icc 0 m, primeLogCoeff n = Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  rw [Finset.sum_filter]
  apply Finset.sum_congr _ _
  · ext n
    simp [Nat.mem_primesLE]
    omega
  · intro n _
    unfold primeLogCoeff
    by_cases hn : n.Prime <;> simp [hn]

theorem slopeWeight_differentiable {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ GppPartialSummation.slopeWeight x := by
  unfold GppPartialSummation.slopeWeight
  fun_prop (disch := positivity)

theorem slope_abel_identity (m : ℕ) :
    ∑ n ∈ Finset.Icc 0 m,
        GppPartialSummation.slopeWeight n * primeLogCoeff n =
      GppPartialSummation.slopeWeight m * Chebyshev.theta m -
        ∫ t in Set.Ioc (2 : ℝ) m,
          deriv GppPartialSummation.slopeWeight t *
            Chebyshev.theta t := by
  have h := sum_mul_eq_sub_integral_mul₁ primeLogCoeff
    (by simp [primeLogCoeff]) (by simp [primeLogCoeff]) (m : ℝ)
    (fun t ht => slopeWeight_differentiable (by
      have := ht.1
      linarith))
    (by
      apply ContinuousOn.integrableOn_Icc
      intro t ht
      rw [GppAbelTheta.slopeWeight_deriv (by
        have := ht.1
        linarith : (0:ℝ) < t)]
      fun_prop (disch := positivity))
  rw [Nat.floor_natCast, sum_primeLogCoeff] at h
  rw [h]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem
    measurableSet_Ioc] with t ht
  congr 1
  rw [← sum_primeLogCoeff ⌊t⌋₊]
  rfl

end GppAbelIdentification

#print axioms GppAbelIdentification.sum_primeLogCoeff
#print axioms GppAbelIdentification.slope_abel_identity

namespace GppAbelLowerBound

theorem slope_sum_eq_abel (m : ℕ) :
    ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p =
      GppPartialSummation.slopeWeight m * Chebyshev.theta m -
        ∫ t in Set.Ioc (2 : ℝ) m,
          deriv GppPartialSummation.slopeWeight t *
            Chebyshev.theta t := by
  rw [← GppAbelIdentification.slope_abel_identity]
  unfold GppConcreteSeparation.primeRealSet
  rw [Finset.sum_image]
  · symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Nat.mem_primesLE] at hn
      simp only [Finset.mem_Icc]
      omega
    · intro n hn hnot
      simp only [Finset.mem_Icc] at hn
      have hprime : ¬ n.Prime := by
        intro hp
        apply hnot
        simp [Nat.mem_primesLE, hp, hn.2]
      unfold GppAbelIdentification.primeLogCoeff
      simp [hprime]
    · intro n hn
      simp only [Nat.mem_primesLE] at hn
      unfold GppAbelIdentification.primeLogCoeff
        GppPartialSummation.slopeWeight
        GppCentreSeparation.slopeCoeff
      simp [hn.2]
      ring
  · intro a _ b _ hab
    exact_mod_cast hab

theorem slope_ge_of_integral_bound {m : ℕ} {c E : ℝ}
    (hboundary : c * m * GppPartialSummation.slopeWeight m ≤
      GppPartialSummation.slopeWeight m * Chebyshev.theta m)
    (hintegral : ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t ≤
      c * ∫ t in Set.Ioc (2 : ℝ) m,
          deriv GppPartialSummation.slopeWeight t * t + E)
    (hmain : 4 * c * Real.sqrt m * (Real.log m - 2) - E ≤
      c * m * GppPartialSummation.slopeWeight m -
        c * ∫ t in Set.Ioc (2 : ℝ) m,
          deriv GppPartialSummation.slopeWeight t * t) :
    4 * c * Real.sqrt m * (Real.log m - 2) - E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p := by
  rw [slope_sum_eq_abel]
  linarith

theorem exists_separation_of_slope_lower {a c : ℝ}
    (hslope : ∃ N0 E : ℕ, ∀ k : ℕ,
      4 * c * Real.sqrt (N0 + k) * (Real.log (N0 + k) - 2) - E ≤
        ∑ p ∈ GppConcreteSeparation.primeRealSet (N0 + k),
          GppCentreSeparation.slopeCoeff p)
    (ha : ∀ m : ℕ, ∃ N0 : ℕ, ∀ k : ℕ,
      a * Real.sqrt (N0 + k) * Real.log (N0 + k) ≤
        4 * c * Real.sqrt (N0 + k) * (Real.log (N0 + k) - 2) - m) :
    ∃ N0 : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N0 + k) * Real.log (N0 + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N0 + k)) σ| := by
  obtain ⟨N1, E, h1⟩ := hslope
  obtain ⟨N2, h2⟩ := ha E
  refine ⟨max N1 N2, fun k σ => ?_⟩
  set m := max N1 N2 + k with hmdef
  have hm1 : ∃ j, m = N1 + j :=
    ⟨m - N1, by
      have : N1 ≤ m :=
        le_trans (le_max_left _ _) (Nat.le_add_right _ _)
      omega⟩
  have hm2 : ∃ j, m = N2 + j :=
    ⟨m - N2, by
      have : N2 ≤ m :=
        le_trans (le_max_right _ _) (Nat.le_add_right _ _)
      omega⟩
  obtain ⟨j1, hj1⟩ := hm1
  obtain ⟨j2, hj2⟩ := hm2
  apply GppSlopeAsymptotic.separation_of_slope_ge _ σ
  have hs := h1 j1
  have hmain := h2 j2
  rw [← hj1] at hs
  rw [← hj2] at hmain
  linarith

end GppAbelLowerBound

#print axioms GppAbelLowerBound.slope_sum_eq_abel
#print axioms GppAbelLowerBound.slope_ge_of_integral_bound

namespace GppPrimePowerExcess

theorem separation_of_excess_log_sq {m : ℕ} {a c K E : ℝ}
    (hlambda : 4 * c * Real.sqrt m * (Real.log m - 2) - E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p + K * (Real.log m) ^ 2)
    (hmain : a * Real.sqrt m * Real.log m ≤
      4 * c * Real.sqrt m * (Real.log m - 2) - E -
        K * (Real.log m) ^ 2) (σ : ℝ) :
    a * Real.sqrt m * Real.log m * |σ - 1 / 2| ≤
      |GppCentreSeparation.primeDifference
        (GppConcreteSeparation.primeRealSet m) σ| := by
  apply GppSlopeAsymptotic.separation_of_slope_ge _ σ
  linarith

theorem log_sq_div_sqrt_log_tendsto_zero :
    Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 /
      (Real.sqrt x * Real.log x)) Filter.atTop (nhds 0) := by
  have h : (fun x : ℝ => (Real.log x) ^ 2 /
      (Real.sqrt x * Real.log x)) =ᶠ[Filter.atTop]
      fun x : ℝ => Real.log x / Real.sqrt x := by
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    field_simp
    ring
  rw [Filter.Tendsto.congr' h]
  have hratio := GppThresholdEventual.tendsto_ratio_zero
  have h2 : Filter.Tendsto (fun x : ℝ => 2 / Real.sqrt x)
      Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.const_div_atTop
    exact Real.tendsto_sqrt_atTop
  have := hratio.sub h2
  simpa using this

end GppPrimePowerExcess

#print axioms GppPrimePowerExcess.separation_of_excess_log_sq
#print axioms GppPrimePowerExcess.log_sq_div_sqrt_log_tendsto_zero

namespace GppAbelIntegrand

theorem integrand_le_of_theta_ge {t c : ℝ}
    (ht : Real.exp 2 ≤ t)
    (htheta : c * t ≤ Chebyshev.theta t) :
    deriv GppPartialSummation.slopeWeight t * Chebyshev.theta t ≤
      deriv GppPartialSummation.slopeWeight t * (c * t) := by
  have hw := GppAbelTheta.slopeWeight_deriv_nonpos ht
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hw
    (sub_nonneg.2 htheta)]

theorem integrand_le_upper {t : ℝ} (ht : 0 ≤ t) :
    deriv GppPartialSummation.slopeWeight t * Chebyshev.theta t ≤
      |deriv GppPartialSummation.slopeWeight t| * (Real.log 4 * t) := by
  have htheta : Chebyshev.theta t ≤ Real.log 4 * t :=
    Chebyshev.theta_le_log4_mul_x ht
  have htheta0 : 0 ≤ Chebyshev.theta t := by
    unfold Chebyshev.theta
    positivity
  calc deriv GppPartialSummation.slopeWeight t * Chebyshev.theta t
      ≤ |deriv GppPartialSummation.slopeWeight t| *
          Chebyshev.theta t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) htheta0
    _ ≤ |deriv GppPartialSummation.slopeWeight t| *
          (Real.log 4 * t) :=
        mul_le_mul_of_nonneg_left htheta (abs_nonneg _)

theorem boundary_ge {m : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (htheta : c * m ≤ Chebyshev.theta m) :
    c * m * GppPartialSummation.slopeWeight m ≤
      GppPartialSummation.slopeWeight m * Chebyshev.theta m := by
  unfold GppPartialSummation.slopeWeight
  have hlog : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hm)
  have hw : 0 ≤ 2 * Real.log (m : ℝ) / Real.sqrt m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left htheta hw]

end GppAbelIntegrand

#print axioms GppAbelIntegrand.integrand_le_of_theta_ge
#print axioms GppAbelIntegrand.integrand_le_upper
#print axioms GppAbelIntegrand.boundary_ge

namespace GppAbelMainTerm

theorem main_term_algebra {m A c : ℝ}
    (hparts : ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * t =
      m * GppPartialSummation.slopeWeight m -
        A * GppPartialSummation.slopeWeight A -
        (4 * Real.sqrt m * (Real.log m - 2) -
          4 * Real.sqrt A * (Real.log A - 2))) :
    c * m * GppPartialSummation.slopeWeight m -
        c * ∫ t in Set.Ioc A m,
          deriv GppPartialSummation.slopeWeight t * t =
      4 * c * Real.sqrt m * (Real.log m - 2) +
        c * (A * GppPartialSummation.slopeWeight A -
          4 * Real.sqrt A * (Real.log A - 2)) := by
  rw [hparts]
  ring

theorem slope_ge_of_split_bounds {m : ℕ} {A c E : ℝ}
    (hboundary : c * m * GppPartialSummation.slopeWeight m ≤
      GppPartialSummation.slopeWeight m * Chebyshev.theta m)
    (hintegral : ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t ≤
      c * ∫ t in Set.Ioc A m,
          deriv GppPartialSummation.slopeWeight t * t + E)
    (hparts : ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * t =
      m * GppPartialSummation.slopeWeight m -
        A * GppPartialSummation.slopeWeight A -
        (4 * Real.sqrt m * (Real.log m - 2) -
          4 * Real.sqrt A * (Real.log A - 2))) :
    4 * c * Real.sqrt m * (Real.log m - 2) +
        c * (A * GppPartialSummation.slopeWeight A -
          4 * Real.sqrt A * (Real.log A - 2)) - E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p := by
  rw [GppAbelLowerBound.slope_sum_eq_abel]
  have hmain := main_term_algebra (c := c) hparts
  linarith

end GppAbelMainTerm

#print axioms GppAbelMainTerm.main_term_algebra
#print axioms GppAbelMainTerm.slope_ge_of_split_bounds

namespace GppAbelFTC

open MeasureTheory intervalIntegral

theorem integral_t_mul_deriv {A m : ℝ} (hA : 0 < A) (hm : A ≤ m) :
    ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * t =
      m * GppPartialSummation.slopeWeight m -
        A * GppPartialSummation.slopeWeight A -
        (4 * Real.sqrt m * (Real.log m - 2) -
          4 * Real.sqrt A * (Real.log A - 2)) := by
  rw [← intervalIntegral.integral_of_le hm]
  have hderiv : ∀ t ∈ Set.uIcc A m,
      HasDerivAt (fun x : ℝ => x * GppPartialSummation.slopeWeight x -
        4 * Real.sqrt x * (Real.log x - 2))
        (deriv GppPartialSummation.slopeWeight t * t) t := by
    intro t ht
    have htpos : 0 < t := by
      have hmem : t ∈ Set.Icc A m := by
        rwa [Set.uIcc_of_le hm] at ht
      linarith [hmem.1]
    have hw : HasDerivAt GppPartialSummation.slopeWeight
        (deriv GppPartialSummation.slopeWeight t) t :=
      (GppAbelIdentification.slopeWeight_differentiable htpos).hasDerivAt
    have hprod := (hasDerivAt_id t).mul hw
    have hanti : HasDerivAt
        (fun x : ℝ => 4 * Real.sqrt x * (Real.log x - 2))
        (GppPartialSummation.slopeWeight t) t := by
      have h := GppSlopeAsymptotic.antiderivative_deriv htpos
      unfold GppPartialSummation.slopeWeight
      rw [← h]
      exact (by
        fun_prop (disch := positivity) :
        DifferentiableAt ℝ
          (fun x : ℝ => 4 * Real.sqrt x * (Real.log x - 2)) t).hasDerivAt
    have hsub := hprod.sub hanti
    convert hsub using 1
    simp only [id_eq]
    ring
  have hint : IntervalIntegrable
      (fun t => deriv GppPartialSummation.slopeWeight t * t)
      volume A m := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have htpos : 0 < t := by
      have hmem : t ∈ Set.Icc A m := by
        rwa [Set.uIcc_of_le hm] at ht
      linarith [hmem.1]
    rw [GppAbelTheta.slopeWeight_deriv htpos]
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

end GppAbelFTC

#print axioms GppAbelFTC.integral_t_mul_deriv

namespace GppMertensExcess

open ArithmeticFunction

theorem sum_log_prime_div_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ Nat.primesLE m, Real.log p / p ≤
      Real.log m + (Real.log 4 + 4) := by
  have hsum : ∑ p ∈ Nat.primesLE m, Real.log p / p ≤
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Nat.mem_primesLE] at hp
      simp only [Finset.mem_Ioc]
      exact ⟨hp.2.pos, hp.1⟩
    · intro d hd hnot
      simp only [Finset.mem_Ioc] at hd
      positivity
    · intro p hp
      simp only [Nat.mem_primesLE] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  exact le_trans hsum (GppMertens.mertens_first m hm).2

theorem square_excess_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p ≤
      4 * Real.log m * (Real.log m + (Real.log 4 + 4)) := by
  have hterm : ∀ p ∈ Nat.primesLE m,
      4 * (Real.log p) ^ 2 / p ≤
        4 * Real.log m * (Real.log p / p) := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hlogle : Real.log (p : ℝ) ≤ Real.log m :=
      Real.log_le_log hppos (by exact_mod_cast hp.1)
    rw [div_le_iff₀ hppos]
    nlinarith [mul_le_mul_of_nonneg_left hlogle hlogp]
  calc ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p
      ≤ ∑ p ∈ Nat.primesLE m,
          4 * Real.log m * (Real.log p / p) :=
        Finset.sum_le_sum hterm
    _ = 4 * Real.log m *
          ∑ p ∈ Nat.primesLE m, Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ 4 * Real.log m * (Real.log m + (Real.log 4 + 4)) := by
        apply mul_le_mul_of_nonneg_left (sum_log_prime_div_le hm)
        have hlogm : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hm)
        positivity

end GppMertensExcess

#print axioms GppMertensExcess.sum_log_prime_div_le
#print axioms GppMertensExcess.square_excess_le

namespace GppAbelIntegralSplit

open MeasureTheory

theorem integral_split_le {A m c E : ℝ}
    (h2A : 2 ≤ A) (hAm : A ≤ m)
    (hAexp : Real.exp 2 ≤ A)
    (htheta : ∀ t : ℝ, A ≤ t → c * t ≤ Chebyshev.theta t)
    (hint1 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc 2 A))
    (hint2 : IntegrableOn
      (fun t => |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t)) (Set.Ioc 2 A))
    (hint3 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc A m))
    (hint4 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t * (c * t))
      (Set.Ioc A m))
    (hconst : ∫ t in Set.Ioc (2 : ℝ) A,
        |deriv GppPartialSummation.slopeWeight t| *
          (Real.log 4 * t) ≤ E) :
    ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t ≤
      c * ∫ t in Set.Ioc A m,
          deriv GppPartialSummation.slopeWeight t * t + E := by
  have hsplit : ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t =
      (∫ t in Set.Ioc (2 : ℝ) A,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t) +
      ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t := by
    rw [← integral_Ioc_add_integral_Ioc hint1 hint3 h2A hAm]
  have hfirst : ∫ t in Set.Ioc (2 : ℝ) A,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t ≤ E := by
    refine le_trans ?_ hconst
    apply integral_mono_ae hint1 hint2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact GppAbelIntegrand.integrand_le_upper (by linarith [ht.1])
  have hsecond : ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t ≤
      ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * (c * t) := by
    apply integral_mono_ae hint3 hint4
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact GppAbelIntegrand.integrand_le_of_theta_ge
      (le_trans hAexp ht.1.le) (htheta t ht.1.le)
  have hfactor : ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * (c * t) =
      c * ∫ t in Set.Ioc A m,
        deriv GppPartialSummation.slopeWeight t * t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  rw [hsplit]
  linarith

end GppAbelIntegralSplit

#print axioms GppAbelIntegralSplit.integral_split_le

namespace GppAbelCoefficient

open MeasureTheory

theorem slope_ge_of_theta {m : ℕ} {A c E : ℝ}
    (hApos : 0 < A) (h2A : 2 ≤ A) (hAm : A ≤ m)
    (hAexp : Real.exp 2 ≤ A) (hm : 1 ≤ m)
    (htheta : ∀ t : ℝ, A ≤ t → c * t ≤ Chebyshev.theta t)
    (hint1 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc 2 A))
    (hint2 : IntegrableOn
      (fun t => |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t)) (Set.Ioc 2 A))
    (hint3 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc A m))
    (hint4 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t * (c * t))
      (Set.Ioc A m))
    (hconst : ∫ t in Set.Ioc (2 : ℝ) A,
        |deriv GppPartialSummation.slopeWeight t| *
          (Real.log 4 * t) ≤ E) :
    4 * c * Real.sqrt m * (Real.log m - 2) +
        c * (A * GppPartialSummation.slopeWeight A -
          4 * Real.sqrt A * (Real.log A - 2)) - E ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p := by
  apply GppAbelMainTerm.slope_ge_of_split_bounds
  · exact GppAbelIntegrand.boundary_ge hm
      (htheta m (by exact_mod_cast hAm))
  · exact GppAbelIntegralSplit.integral_split_le h2A hAm hAexp
      htheta hint1 hint2 hint3 hint4 hconst
  · exact GppAbelFTC.integral_t_mul_deriv hApos hAm

end GppAbelCoefficient

#print axioms GppAbelCoefficient.slope_ge_of_theta

namespace GppThetaRealEventual

theorem theta_eq_floor (t : ℝ) :
    Chebyshev.theta t = Chebyshev.theta ⌊t⌋₊ := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]

theorem exists_theta_real_eventually {c : ℝ} (hc : c < Real.log 2) :
    ∃ A : ℝ, ∀ t : ℝ, A ≤ t → c * t ≤ Chebyshev.theta t := by
  obtain ⟨c', hc'c, hc'log⟩ := exists_between hc
  obtain ⟨N₀, hN₀⟩ := GppThetaEventual.theta_eventually hc'log
  refine ⟨max (N₀ + 1) ((c' - c)⁻¹ * c'), ?_⟩
  intro t ht
  have htN : (N₀ : ℝ) + 1 ≤ t := le_trans (le_max_left _ _) ht
  have htlarge : ((c' - c)⁻¹ * c') ≤ t :=
    le_trans (le_max_right _ _) ht
  have hfloorN : N₀ ≤ ⌊t⌋₊ := by
    rw [Nat.le_floor_iff (by positivity : (0:ℝ) ≤ t)]
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊t⌋₊ = N₀ + k :=
    ⟨⌊t⌋₊ - N₀, by omega⟩
  have htheta := hN₀ k
  rw [← hk] at htheta
  have hfloor : t - 1 ≤ ⌊t⌋₊ := by
    linarith [Nat.lt_floor_add_one t]
  have hc'pos : 0 < c' - c := sub_pos.2 hc'c
  have hct : c * t ≤ c' * (t - 1) := by
    by_cases hc'0 : c' ≤ 0
    · have ht0 : 0 ≤ t := by positivity
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc'0 ht0]
    · have hc'pos' : 0 < c' := lt_of_not_ge hc'0
      have hmul : c' ≤ (c' - c) * t := by
        have h := mul_le_mul_of_nonneg_left htlarge hc'pos.le
        rwa [mul_inv_cancel_left₀ hc'pos.ne'] at h
      nlinarith
  rw [theta_eq_floor]
  nlinarith [htheta, hct, hfloor, hc'pos]

end GppThetaRealEventual

#print axioms GppThetaRealEventual.theta_eq_floor
#print axioms GppThetaRealEventual.exists_theta_real_eventually

namespace GppHigherPrimePower

theorem term_le_log_mul {p k m : ℕ}
    (hp : p.Prime) (hk : 3 ≤ k) (hpm : p ^ k ≤ m) :
    2 * k * (Real.log p) ^ 2 / Real.sqrt (p ^ k) ≤
      2 * Real.log m * (Real.log p / Real.sqrt (p ^ 3)) := by
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hklog : k * Real.log p ≤ Real.log m := by
    have h : Real.log ((p ^ k : ℕ) : ℝ) ≤ Real.log m :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpm)
    rwa [Nat.cast_pow, Real.log_pow] at h
  have hsqrt : Real.sqrt ((p ^ 3 : ℕ) : ℝ) ≤
      Real.sqrt ((p ^ k : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.pow_le_pow_right hp.pos hk
  have hsqrtpos : 0 < Real.sqrt ((p ^ 3 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt ((p ^ k : ℕ) : ℝ))]
  have h1 : 2 * k * (Real.log p) ^ 2 ≤
      2 * Real.log m * Real.log p := by nlinarith [hklog, hlogp]
  have h2 : (2 * Real.log m * (Real.log p /
        Real.sqrt ((p ^ 3 : ℕ) : ℝ))) *
        Real.sqrt ((p ^ k : ℕ) : ℝ) ≥
      2 * Real.log m * Real.log p := by
    by_cases hlogm : Real.log (m : ℝ) ≤ 0
    · nlinarith [hlogp, hsqrtpos, Real.sqrt_nonneg ((p ^ k : ℕ) : ℝ)]
    · have hlogmpos : 0 < Real.log (m : ℝ) := lt_of_not_ge hlogm
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hsqrtpos]
      nlinarith [mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg hlogmpos.le hlogp)]
  linarith

theorem excess_le_of_sum_bound {m : ℕ} {K excess : ℝ}
    (hsquare : excess ≤
      4 * Real.log m * (Real.log m + (Real.log 4 + 4)) +
        K * Real.log m) :
    excess ≤ (4 * (Real.log m + (Real.log 4 + 4)) + K) *
      Real.log m := by
  nlinarith

end GppHigherPrimePower

#print axioms GppHigherPrimePower.term_le_log_mul
#print axioms GppHigherPrimePower.excess_le_of_sum_bound

namespace GppThetaIntegrable

open MeasureTheory

theorem theta_measurable : Measurable Chebyshev.theta := by
  have h : Chebyshev.theta =
      fun t : ℝ => Chebyshev.theta ⌊t⌋₊ := by
    funext t
    exact GppThetaRealEventual.theta_eq_floor t
  rw [h]
  exact measurable_of_countable.comp Nat.measurable_floor

theorem integrableOn_deriv_mul_theta {a b : ℝ}
    (ha : 0 < a) :
    IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc a b) := by
  have hderiv_cont : ContinuousOn
      (fun t => deriv GppPartialSummation.slopeWeight t)
      (Set.Icc a b) := by
    intro t ht
    rw [GppAbelTheta.slopeWeight_deriv (by linarith [ht.1])]
    fun_prop (disch := positivity)
  have hmajor : IntegrableOn
      (fun t => |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t)) (Set.Ioc a b) := by
    apply ContinuousOn.integrableOn_Ioc
    apply ContinuousOn.mul
    · exact hderiv_cont.abs.mono Set.Ioc_subset_Icc_self
    · fun_prop
  apply IntegrableOn.of_bound hmajor
  · exact ((hderiv_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).mul
      (theta_measurable.aestronglyMeasurable.restrict)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have htheta0 : 0 ≤ Chebyshev.theta t := by
      unfold Chebyshev.theta
      positivity
    rw [abs_of_nonneg htheta0]
    exact mul_le_mul_of_nonneg_left
      (Chebyshev.theta_le_log4_mul_x (by linarith [ht.1]))
      (abs_nonneg _)

theorem integrableOn_abs_deriv_mul {a b : ℝ}
    (ha : 0 < a) :
    IntegrableOn
      (fun t => |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t)) (Set.Ioc a b) := by
  apply ContinuousOn.integrableOn_Ioc
  apply ContinuousOn.mul _ (by fun_prop)
  apply ContinuousOn.abs
  intro t ht
  rw [GppAbelTheta.slopeWeight_deriv (by linarith [ht.1])]
  fun_prop (disch := positivity)

theorem integrableOn_deriv_mul_linear {a b c : ℝ}
    (ha : 0 < a) :
    IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t * (c * t))
      (Set.Ioc a b) := by
  apply ContinuousOn.integrableOn_Ioc
  apply ContinuousOn.mul _ (by fun_prop)
  intro t ht
  rw [GppAbelTheta.slopeWeight_deriv (by linarith [ht.1])]
  fun_prop (disch := positivity)

end GppThetaIntegrable

#print axioms GppThetaIntegrable.theta_measurable
#print axioms GppThetaIntegrable.integrableOn_deriv_mul_theta
#print axioms GppThetaIntegrable.integrableOn_abs_deriv_mul
#print axioms GppThetaIntegrable.integrableOn_deriv_mul_linear

namespace GppAbelEventual

open MeasureTheory

theorem exists_slope_eventually {c : ℝ} (hc : c < Real.log 2) :
    ∃ A E : ℝ, ∀ m : ℕ, A ≤ m →
      4 * c * Real.sqrt m * (Real.log m - 2) - E ≤
        ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p := by
  obtain ⟨A₀, hA₀⟩ :=
    GppThetaRealEventual.exists_theta_real_eventually hc
  set A := max (max A₀ (Real.exp 2)) 2 with hAdef
  set E := ∫ t in Set.Ioc (2 : ℝ) A,
      |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t) -
    c * (A * GppPartialSummation.slopeWeight A -
      4 * Real.sqrt A * (Real.log A - 2)) with hEdef
  refine ⟨A, E, ?_⟩
  intro m hm
  have hA2 : 2 ≤ A := le_max_right _ _
  have hAexp : Real.exp 2 ≤ A :=
    le_trans (le_max_right A₀ _) (le_max_left _ _)
  have hApos : 0 < A := by linarith
  have hm1 : 1 ≤ m := by
    by_contra h
    interval_cases m
    norm_num at hm
    linarith
  have h := GppAbelCoefficient.slope_ge_of_theta
    (A := A) (c := c)
    (E := ∫ t in Set.Ioc (2 : ℝ) A,
      |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t))
    hApos hA2 hm hAexp hm1
    (fun t ht => hA₀ t (le_trans (le_trans (le_max_left A₀ _)
      (le_max_left _ _)) ht))
    (GppThetaIntegrable.integrableOn_deriv_mul_theta (by norm_num))
    (GppThetaIntegrable.integrableOn_abs_deriv_mul (by norm_num))
    (GppThetaIntegrable.integrableOn_deriv_mul_theta hApos)
    (GppThetaIntegrable.integrableOn_deriv_mul_linear hApos)
    le_rfl
  dsimp [E]
  linarith

end GppAbelEventual

#print axioms GppAbelEventual.exists_slope_eventually

namespace GppAbelSeparation

theorem exists_separation {a : ℝ} (ha : a < 4 * Real.log 2) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| := by
  obtain ⟨c, hac, hclog⟩ : ∃ c : ℝ, a / 4 < c ∧ c < Real.log 2 := by
    obtain ⟨c, h1, h2⟩ := exists_between (show a / 4 < Real.log 2 by linarith)
    exact ⟨c, h1, h2⟩
  obtain ⟨A, E, hA⟩ := GppAbelEventual.exists_slope_eventually hclog
  have hgap : 0 < 4 * c - a := by linarith
  refine ⟨⌈max (max A 1)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊, ?_⟩
  intro k σ
  set m := ⌈max (max A 1)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ + k with hmdef
  have hmA : A ≤ m := by
    have h1 : max (max A 1)
        (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) ≤ m := by
      calc max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))
          ≤ ⌈max (max A 1)
              (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := by
            rw [hmdef]
            exact_mod_cast Nat.le_add_right _ _
    exact le_trans (le_trans (le_max_left A 1) (le_max_left _ _)) h1
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 : max (max A 1)
        (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) ≤ m := by
      calc max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))
          ≤ ⌈max (max A 1)
              (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := by
            rw [hmdef]
            exact_mod_cast Nat.le_add_right _ _
    exact le_trans (le_trans (le_max_right A 1) (le_max_left _ _)) h1
  have hmexp : Real.exp ((8 * c + |E| + 1) / (4 * c - a)) ≤ m := by
    calc Real.exp ((8 * c + |E| + 1) / (4 * c - a))
        ≤ max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
          le_max_right _ _
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hlogm : (8 * c + |E| + 1) / (4 * c - a) ≤ Real.log m := by
    rw [← Real.log_exp ((8 * c + |E| + 1) / (4 * c - a))]
    exact Real.log_le_log (Real.exp_pos _) hmexp
  have hsqrt : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hmain : a * Real.sqrt m * Real.log m ≤
      4 * c * Real.sqrt m * (Real.log m - 2) - E := by
    have hgaplog : 8 * c + |E| + 1 ≤
        (4 * c - a) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlogm
      linarith
    have hE : E ≤ |E| * Real.sqrt m := by
      calc E ≤ |E| := le_abs_self E
        _ ≤ |E| * Real.sqrt m :=
            le_mul_of_one_le_right (abs_nonneg E) hsqrt
    nlinarith [hgaplog, hE, hsqrt,
      mul_nonneg (abs_nonneg E) (sub_nonneg.2 hsqrt)]
  exact GppSlopeAsymptotic.separation_of_slope_ge
    (le_trans hmain (hA m hmA)) σ

end GppAbelSeparation

#print axioms GppAbelSeparation.exists_separation

namespace GppSummableHigherPower

theorem log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < x ^ (1 / 4 : ℝ) by positivity)
  have hlog : Real.log (x ^ (1 / 4 : ℝ)) = Real.log x / 4 := by
    rw [Real.log_rpow hx]
    ring
  rw [hlog] at h
  linarith

theorem term_le {p : ℕ} (hp : p.Prime) :
    Real.log p / Real.sqrt (p ^ 3) ≤
      4 / (p : ℝ) ^ (5 / 4 : ℝ) := by
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsqrt : Real.sqrt ((p ^ 3 : ℕ) : ℝ) =
      (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hppos.le]
    norm_num
  rw [hsqrt, div_le_div_iff₀ (by positivity) (by positivity)]
  have hlog := log_le_four_rpow_quarter hppos
  have hpow : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) =
      (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hppos]
    norm_num
  nlinarith [mul_le_mul_of_nonneg_right hlog
    (Real.rpow_nonneg hppos.le (5 / 4 : ℝ)), hpow]

theorem exists_sum_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, Real.log p / Real.sqrt (p ^ 3) ≤ K := by
  have hsumm : Summable fun n : ℕ => 4 / (n : ℝ) ^ (5 / 4 : ℝ) := by
    have h := summable_nat_rpow_inv.2 (show (1:ℝ) < 5 / 4 by norm_num)
    simpa [div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5 / 4)] using
      h.mul_left 4
  refine ⟨∑' n : ℕ, 4 / (n : ℝ) ^ (5 / 4 : ℝ), ?_⟩
  intro m
  calc ∑ p ∈ Nat.primesLE m, Real.log p / Real.sqrt (p ^ 3)
      ≤ ∑ p ∈ Nat.primesLE m, 4 / (p : ℝ) ^ (5 / 4 : ℝ) :=
        Finset.sum_le_sum fun p hp =>
          term_le (Nat.mem_primesLE.1 hp).2
    _ ≤ ∑' n : ℕ, 4 / (n : ℝ) ^ (5 / 4 : ℝ) :=
        hsumm.sum_le_tsum _ (fun n _ => by positivity)

end GppSummableHigherPower

#print axioms GppSummableHigherPower.log_le_four_rpow_quarter
#print axioms GppSummableHigherPower.term_le
#print axioms GppSummableHigherPower.exists_sum_bound

namespace GppPNTSeparation

theorem separation_of_theta_eventually {a c : ℝ}
    (hac : a < 4 * c)
    (htheta : ∃ A : ℝ, ∀ t : ℝ, A ≤ t → c * t ≤ Chebyshev.theta t) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| := by
  obtain ⟨A₀, hA₀⟩ := htheta
  set A := max (max A₀ (Real.exp 2)) 2 with hAdef
  set E := ∫ t in Set.Ioc (2 : ℝ) A,
      |deriv GppPartialSummation.slopeWeight t| *
        (Real.log 4 * t) -
    c * (A * GppPartialSummation.slopeWeight A -
      4 * Real.sqrt A * (Real.log A - 2)) with hEdef
  have hA2 : 2 ≤ A := le_max_right _ _
  have hAexp : Real.exp 2 ≤ A :=
    le_trans (le_max_right A₀ _) (le_max_left _ _)
  have hApos : 0 < A := by linarith
  have hslope : ∀ m : ℕ, A ≤ m →
      4 * c * Real.sqrt m * (Real.log m - 2) - E ≤
        ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p := by
    intro m hm
    have hm1 : 1 ≤ m := by
      by_contra h
      interval_cases m
      norm_num at hm
      linarith
    have h := GppAbelCoefficient.slope_ge_of_theta
      (A := A) (c := c)
      (E := ∫ t in Set.Ioc (2 : ℝ) A,
        |deriv GppPartialSummation.slopeWeight t| *
          (Real.log 4 * t))
      hApos hA2 hm hAexp hm1
      (fun t ht => hA₀ t (le_trans
        (le_trans (le_max_left A₀ _) (le_max_left _ _)) ht))
      (GppThetaIntegrable.integrableOn_deriv_mul_theta (by norm_num))
      (GppThetaIntegrable.integrableOn_abs_deriv_mul (by norm_num))
      (GppThetaIntegrable.integrableOn_deriv_mul_theta hApos)
      (GppThetaIntegrable.integrableOn_deriv_mul_linear hApos)
      le_rfl
    dsimp [E]
    linarith
  have hgap : 0 < 4 * c - a := by linarith
  refine ⟨⌈max (max A 1)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊, ?_⟩
  intro k σ
  set m := ⌈max (max A 1)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ + k with hmdef
  have hmA : A ≤ m := by
    calc A ≤ max (max A 1)
          (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
        le_trans (le_max_left A 1) (le_max_left _ _)
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hm1 : (1 : ℝ) ≤ m := by
    calc (1 : ℝ) ≤ max (max A 1)
          (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
        le_trans (le_max_right A 1) (le_max_left _ _)
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hmexp : Real.exp ((8 * c + |E| + 1) / (4 * c - a)) ≤ m := by
    calc Real.exp ((8 * c + |E| + 1) / (4 * c - a))
        ≤ max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
          le_max_right _ _
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hlogm : (8 * c + |E| + 1) / (4 * c - a) ≤ Real.log m := by
    rw [← Real.log_exp ((8 * c + |E| + 1) / (4 * c - a))]
    exact Real.log_le_log (Real.exp_pos _) hmexp
  have hsqrt : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hmain : a * Real.sqrt m * Real.log m ≤
      4 * c * Real.sqrt m * (Real.log m - 2) - E := by
    have hgaplog : 8 * c + |E| + 1 ≤
        (4 * c - a) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlogm
      linarith
    have hE : E ≤ |E| * Real.sqrt m := by
      calc E ≤ |E| := le_abs_self E
        _ ≤ |E| * Real.sqrt m :=
            le_mul_of_one_le_right (abs_nonneg E) hsqrt
    nlinarith [hgaplog, hE, hsqrt]
  exact GppSlopeAsymptotic.separation_of_slope_ge
    (le_trans hmain (hslope m hmA)) σ

theorem separation_of_pnt
    (hpnt : ∀ c : ℝ, c < 1 →
      ∃ A : ℝ, ∀ t : ℝ, A ≤ t → c * t ≤ Chebyshev.theta t)
    {a : ℝ} (ha : a < 4) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| := by
  obtain ⟨c, hac, hc1⟩ : ∃ c : ℝ, a / 4 < c ∧ c < 1 := by
    obtain ⟨c, h1, h2⟩ := exists_between (show a / 4 < 1 by linarith)
    exact ⟨c, h1, h2⟩
  exact separation_of_theta_eventually (by linarith) (hpnt c hc1)

end GppPNTSeparation

#print axioms GppPNTSeparation.separation_of_theta_eventually
#print axioms GppPNTSeparation.separation_of_pnt

namespace GppSlopeUpper

open MeasureTheory

theorem integral_ge_of_theta_le {A c E : ℝ} {m : ℕ}
    (hA2 : 2 ≤ A) (hAm : A ≤ m) (hAexp : Real.exp 2 ≤ A)
    (htheta : ∀ t : ℝ, A ≤ t → Chebyshev.theta t ≤ c * t)
    (hint1 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc 2 A))
    (hint2 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t) (Set.Ioc A m))
    (hint3 : IntegrableOn
      (fun t => deriv GppPartialSummation.slopeWeight t * (c * t))
      (Set.Ioc A m))
    (hinit : E ≤ ∫ t in Set.Ioc (2 : ℝ) A,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t) :
    c * ∫ t in Set.Ioc A (m : ℝ),
        t * deriv GppPartialSummation.slopeWeight t + E ≤
      ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t := by
  have hpoint : ∀ t ∈ Set.Ioc A (m : ℝ),
      deriv GppPartialSummation.slopeWeight t * (c * t) ≤
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t := by
    intro t ht
    have hderiv : deriv GppPartialSummation.slopeWeight t ≤ 0 :=
      GppAbelTheta.slopeWeight_deriv_nonpos (le_trans hAexp ht.1.le)
    exact mul_le_mul_of_nonpos_left (htheta t ht.1.le) hderiv
  have hmain : ∫ t in Set.Ioc A (m : ℝ),
        deriv GppPartialSummation.slopeWeight t * (c * t) ≤
      ∫ t in Set.Ioc A (m : ℝ),
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t :=
    setIntegral_mono_on hint3 hint2 measurableSet_Ioc hpoint
  have hfactor : ∫ t in Set.Ioc A (m : ℝ),
        deriv GppPartialSummation.slopeWeight t * (c * t) =
      c * ∫ t in Set.Ioc A (m : ℝ),
        t * deriv GppPartialSummation.slopeWeight t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    ring
  have hsplit : ∫ t in Set.Ioc (2 : ℝ) m,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t =
      (∫ t in Set.Ioc (2 : ℝ) A,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t) +
      ∫ t in Set.Ioc A (m : ℝ),
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t :=
    (integral_Ioc_add_integral_Ioc hint1 hint2 hA2 hAm).symm
  rw [hsplit, ← hfactor]
  linarith

theorem slope_le_of_theta_upper {A c E : ℝ} {m : ℕ}
    (hApos : 0 < A) (hA2 : 2 ≤ A) (hAm : A ≤ m)
    (hAexp : Real.exp 2 ≤ A) (hm1 : 1 ≤ m)
    (htheta : ∀ t : ℝ, A ≤ t → Chebyshev.theta t ≤ c * t)
    (hinit : E ≤ ∫ t in Set.Ioc (2 : ℝ) A,
        deriv GppPartialSummation.slopeWeight t *
          Chebyshev.theta t) :
    ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p ≤
      4 * c * Real.sqrt m * (Real.log m - 2) +
        (c * (A * GppPartialSummation.slopeWeight A -
          4 * Real.sqrt A * (Real.log A - 2)) - E) := by
  have hint := integral_ge_of_theta_le hA2 hAm hAexp htheta
    (GppThetaIntegrable.integrableOn_deriv_mul_theta (by norm_num))
    (GppThetaIntegrable.integrableOn_deriv_mul_theta hApos)
    (GppThetaIntegrable.integrableOn_deriv_mul_linear hApos)
    hinit
  have hftc := GppAbelFTC.integral_t_mul_deriv hApos hAm
  have hslope := GppAbelLowerBound.slope_sum_eq_abel hm1
  have hboundary : GppPartialSummation.slopeWeight m *
        Chebyshev.theta m ≤
      GppPartialSummation.slopeWeight m * (c * m) := by
    apply mul_le_mul_of_nonneg_left (htheta m hAm)
    unfold GppPartialSummation.slopeWeight
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  rw [hslope]
  nlinarith [hint, hftc, hboundary]

end GppSlopeUpper

#print axioms GppSlopeUpper.integral_ge_of_theta_le
#print axioms GppSlopeUpper.slope_le_of_theta_upper

namespace GppPNTForm

open Filter Topology

theorem tendsto_theta_div_iff :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) ↔
      (∀ c : ℝ, c < 1 →
        ∃ A : ℝ, ∀ x : ℝ, A ≤ x → c * x ≤ Chebyshev.theta x) ∧
      ∀ c : ℝ, 1 < c →
        ∃ A : ℝ, ∀ x : ℝ, A ≤ x → Chebyshev.theta x ≤ c * x := by
  constructor
  · intro h
    constructor
    · intro c hc
      have hev := h.eventually (eventually_gt_nhds hc)
      obtain ⟨A, hA⟩ := eventually_atTop.1 hev
      refine ⟨max A 1, ?_⟩
      intro x hx
      have hxA : A ≤ x := le_trans (le_max_left A 1) hx
      have hxpos : 0 < x := by linarith [le_max_right A 1]
      have hdiv := hA x hxA
      rw [lt_div_iff₀ hxpos] at hdiv
      linarith
    · intro c hc
      have hev := h.eventually (eventually_lt_nhds hc)
      obtain ⟨A, hA⟩ := eventually_atTop.1 hev
      refine ⟨max A 1, ?_⟩
      intro x hx
      have hxA : A ≤ x := le_trans (le_max_left A 1) hx
      have hxpos : 0 < x := by linarith [le_max_right A 1]
      have hdiv := hA x hxA
      rw [div_lt_iff₀ hxpos] at hdiv
      linarith
  · rintro ⟨hlower, hupper⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨A₁, hA₁⟩ := hlower (1 - ε) (by linarith)
    obtain ⟨A₂, hA₂⟩ := hupper (1 + ε) (by linarith)
    refine ⟨max (max A₁ A₂) 1, ?_⟩
    intro x hx
    have hx1 : A₁ ≤ x :=
      le_trans (le_trans (le_max_left A₁ A₂) (le_max_left _ _)) hx
    have hx2 : A₂ ≤ x :=
      le_trans (le_trans (le_max_right A₁ A₂) (le_max_left _ _)) hx
    have hxpos : 0 < x := by
      have : (1 : ℝ) ≤ x :=
        le_trans (le_max_right _ _) hx
      linarith
    have hlow := hA₁ x hx1
    have hup := hA₂ x hx2
    rw [Real.dist_eq, abs_lt]
    constructor <;> rw [div_sub' _ _ _ hxpos.ne'] <;>
      rw [div_lt_iff₀ hxpos] <;> nlinarith

end GppPNTForm

#print axioms GppPNTForm.tendsto_theta_div_iff

namespace GppMultiplicityExcess

theorem multiplicity_le {p k m : ℕ}
    (hp : p.Prime) (hpm : p ^ k ≤ m) :
    k ≤ Real.log m / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have h1 : k * Real.log 2 ≤ k * Real.log p := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact Real.log_le_log (by norm_num)
      (by exact_mod_cast hp.two_le)
  have h2 : k * Real.log p ≤ Real.log m := by
    have h : Real.log ((p ^ k : ℕ) : ℝ) ≤ Real.log m :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpm)
    rwa [Nat.cast_pow, Real.log_pow] at h
  linarith

theorem exists_excess_bound :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2)) ≤
        K * (Real.log m) ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := GppSummableHigherPower.exists_sum_bound
  refine ⟨2 * K₀ / Real.log 2 + 1, ?_⟩
  intro m hm
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
        ⌊Real.log m / Real.log 2⌋₊).filter
          (fun pk => pk.1 ^ pk.2 ≤ m),
      2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2) ≤
        2 * Real.log m *
          (Real.log pk.1 / Real.sqrt (pk.1 ^ 3)) :=
    fun pk hpk => by
      have hmem := Finset.mem_filter.1 hpk
      have hp := (Nat.mem_primesLE.1 (Finset.mem_product.1 hmem.1).1).2
      have hk := (Finset.mem_Icc.1 (Finset.mem_product.1 hmem.1).2).1
      exact GppHigherPrimePower.term_le_log_mul hp hk hmem.2
  calc (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2))
      ≤ ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
          2 * Real.log m *
            (Real.log pk.1 / Real.sqrt (pk.1 ^ 3)) :=
        Finset.sum_le_sum hterm
    _ ≤ (⌊Real.log m / Real.log 2⌋₊ + 1) *
          (2 * Real.log m * K₀) := by
        rw [Finset.sum_filter]
        calc (∑ pk ∈ Nat.primesLE m ×ˢ Finset.Icc 3
                ⌊Real.log m / Real.log 2⌋₊,
              if pk.1 ^ pk.2 ≤ m then
                2 * Real.log m *
                  (Real.log pk.1 / Real.sqrt (pk.1 ^ 3)) else 0)
            ≤ ∑ pk ∈ Nat.primesLE m ×ˢ Finset.Icc 3
                ⌊Real.log m / Real.log 2⌋₊,
                2 * Real.log m *
                  (Real.log pk.1 / Real.sqrt (pk.1 ^ 3)) := by
              apply Finset.sum_le_sum
              intro pk _
              split_ifs with h
              · exact le_rfl
              · positivity
          _ = (Finset.Icc 3 ⌊Real.log m / Real.log 2⌋₊).card *
                (2 * Real.log m *
                  ∑ p ∈ Nat.primesLE m,
                    Real.log p / Real.sqrt (p ^ 3)) := by
              rw [Finset.sum_product_right]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
          _ ≤ (⌊Real.log m / Real.log 2⌋₊ + 1) *
                (2 * Real.log m * K₀) := by
              have hcard :
                  (Finset.Icc 3 ⌊Real.log m / Real.log 2⌋₊).card ≤
                    ⌊Real.log m / Real.log 2⌋₊ + 1 := by
                rw [Nat.card_Icc]
                omega
              have hsum := hK₀ m
              have hsum0 : 0 ≤ ∑ p ∈ Nat.primesLE m,
                  Real.log p / Real.sqrt (p ^ 3) := by positivity
              have hK00 : 0 ≤ K₀ := le_trans hsum0 hsum
              nlinarith [hcard, hsum, hlogm.le, hK00,
                Nat.cast_nonneg (α := ℝ)
                  (Finset.Icc 3 ⌊Real.log m / Real.log 2⌋₊).card]
    _ ≤ (2 * K₀ / Real.log 2 + 1) * (Real.log m) ^ 2 := by
        have hfloor : (⌊Real.log m / Real.log 2⌋₊ : ℝ) ≤
            Real.log m / Real.log 2 :=
          Nat.floor_le (by positivity)
        have hK00 : 0 ≤ K₀ := by
          have hsum := hK₀ m
          have hsum0 : 0 ≤ ∑ p ∈ Nat.primesLE m,
              Real.log p / Real.sqrt (p ^ 3) := by positivity
          exact le_trans hsum0 hsum
        nlinarith [hfloor, hlogm, hlog2, hK00,
          sq_nonneg (Real.log m - 1)]

end GppMultiplicityExcess

#print axioms GppMultiplicityExcess.multiplicity_le
#print axioms GppMultiplicityExcess.exists_excess_bound

namespace GppPNTInput

open Filter Topology

def PNTTheta : Prop :=
  Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)

theorem separation_of_pntTheta (h : PNTTheta)
    {a : ℝ} (ha : a < 4) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| :=
  GppPNTSeparation.separation_of_pnt
    (GppPNTForm.tendsto_theta_div_iff.1 h).1 ha

theorem slope_upper_of_pntTheta (h : PNTTheta)
    {a : ℝ} (ha : 4 < a) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      ∑ p ∈ GppConcreteSeparation.primeRealSet (N₀ + k),
          GppCentreSeparation.slopeCoeff p ≤
        a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  obtain ⟨c, hc1, hac⟩ : ∃ c : ℝ, 1 < c ∧ 4 * c < a := by
    obtain ⟨c, h1, h2⟩ := exists_between (show (1:ℝ) < a / 4 by linarith)
    exact ⟨c, h1, by linarith⟩
  obtain ⟨A₀, hA₀⟩ :=
    (GppPNTForm.tendsto_theta_div_iff.1 h).2 c hc1
  set A := max (max A₀ (Real.exp 2)) 2 with hAdef
  set E := ∫ t in Set.Ioc (2 : ℝ) A,
      deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t with hEdef
  have hA2 : 2 ≤ A := le_max_right _ _
  have hAexp : Real.exp 2 ≤ A :=
    le_trans (le_max_right A₀ _) (le_max_left _ _)
  have hApos : 0 < A := by linarith
  have hslope : ∀ m : ℕ, A ≤ m →
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p ≤
        4 * c * Real.sqrt m * (Real.log m - 2) +
          (c * (A * GppPartialSummation.slopeWeight A -
            4 * Real.sqrt A * (Real.log A - 2)) - E) :=
    fun m hm => GppSlopeUpper.slope_le_of_theta_upper
      hApos hA2 hm hAexp
      (by
        by_contra h1
        interval_cases m
        norm_num at hm
        linarith)
      (fun t ht => hA₀ t (le_trans
        (le_trans (le_max_left A₀ _) (le_max_left _ _)) ht))
      le_rfl
  set C := c * (A * GppPartialSummation.slopeWeight A -
      4 * Real.sqrt A * (Real.log A - 2)) - E with hCdef
  have hgap : 0 < a - 4 * c := by linarith
  refine ⟨⌈max (max A 1)
      (Real.exp ((8 * c + |C| + 1) / (a - 4 * c)))⌉₊, ?_⟩
  intro k
  set m := ⌈max (max A 1)
      (Real.exp ((8 * c + |C| + 1) / (a - 4 * c)))⌉₊ + k with hmdef
  have hmA : A ≤ m := by
    calc A ≤ max (max A 1)
          (Real.exp ((8 * c + |C| + 1) / (a - 4 * c))) :=
        le_trans (le_max_left A 1) (le_max_left _ _)
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |C| + 1) / (a - 4 * c)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hm1 : (1 : ℝ) ≤ m := by
    calc (1 : ℝ) ≤ max (max A 1)
          (Real.exp ((8 * c + |C| + 1) / (a - 4 * c))) :=
        le_trans (le_max_right A 1) (le_max_left _ _)
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |C| + 1) / (a - 4 * c)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hmexp : Real.exp ((8 * c + |C| + 1) / (a - 4 * c)) ≤ m := by
    calc Real.exp ((8 * c + |C| + 1) / (a - 4 * c))
        ≤ max (max A 1)
            (Real.exp ((8 * c + |C| + 1) / (a - 4 * c))) :=
          le_max_right _ _
      _ ≤ ⌈max (max A 1)
            (Real.exp ((8 * c + |C| + 1) / (a - 4 * c)))⌉₊ :=
          Nat.le_ceil _
      _ ≤ m := by
          rw [hmdef]
          exact_mod_cast Nat.le_add_right _ _
  have hlogm : (8 * c + |C| + 1) / (a - 4 * c) ≤ Real.log m := by
    rw [← Real.log_exp ((8 * c + |C| + 1) / (a - 4 * c))]
    exact Real.log_le_log (Real.exp_pos _) hmexp
  have hsqrt : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hmain : 4 * c * Real.sqrt m * (Real.log m - 2) + C ≤
      a * Real.sqrt m * Real.log m := by
    have hgaplog : 8 * c + |C| + 1 ≤
        (a - 4 * c) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlogm
      linarith
    have hC : C ≤ |C| * Real.sqrt m := by
      calc C ≤ |C| := le_abs_self C
        _ ≤ |C| * Real.sqrt m :=
            le_mul_of_one_le_right (abs_nonneg C) hsqrt
    nlinarith [hgaplog, hC, hsqrt]
  exact le_trans (hslope m hmA) hmain

end GppPNTInput

#print axioms GppPNTInput.separation_of_pntTheta
#print axioms GppPNTInput.slope_upper_of_pntTheta

namespace GppSlopeRatio

open Filter Topology

theorem tendsto_slope_ratio_of_pntTheta
    (h : GppPNTInput.PNTTheta) :
    Tendsto
      (fun m : ℕ =>
        (∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p) /
          (Real.sqrt m * Real.log m))
      atTop (𝓝 4) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := GppPNTInput.separation_of_pntTheta h
    (a := 4 - ε) (by linarith)
  obtain ⟨N₂, hN₂⟩ := GppPNTInput.slope_upper_of_pntTheta h
    (a := 4 + ε) (by linarith)
  refine ⟨max (max N₁ N₂) 3, ?_⟩
  intro m hm
  have hm1 : N₁ ≤ m :=
    le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hm
  have hm2 : N₂ ≤ m :=
    le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hm
  have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℕ, m = N₁ + k :=
    ⟨m - N₁, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k : ℕ, m = N₂ + k :=
    ⟨m - N₂, by omega⟩
  have hlower : (4 - ε) * Real.sqrt m * Real.log m ≤
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p := by
    have hsep := hN₁ k₁ 0
    rw [← hk₁] at hsep
    have hF : |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet m) 0| ≤
        (∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p) * (1 / 2) := by
      have hge := GppCentreSeparation.primeDifference_ge
        (s := GppConcreteSeparation.primeRealSet m) (σ := 0)
        (by norm_num)
      have hle : GppCentreSeparation.primeDifference
            (GppConcreteSeparation.primeRealSet m) 0 ≤
          (∑ p ∈ GppConcreteSeparation.primeRealSet m,
            GppCentreSeparation.slopeCoeff p) * (1 / 2) := by
        have hterm : ∀ p ∈ GppConcreteSeparation.primeRealSet m,
            Real.log p * (Real.exp (-(0:ℝ) * Real.log p) -
              Real.exp (-(1 - 0) * Real.log p)) ≤
            GppCentreSeparation.slopeCoeff p * (1 / 2) := by
          intro p hp
          have hp1 : 1 < p := by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
            have hqprime := (Nat.mem_primesLE.1 hq).2
            exact_mod_cast hqprime.one_lt
          have hpos : 0 ≤ GppCentreSeparation.slopeCoeff p := by
            unfold GppCentreSeparation.slopeCoeff
            positivity
          have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
          have hexp : Real.exp (-(1 - (0:ℝ)) * Real.log p) ≤ 1 := by
            apply Real.exp_le_one_iff.2
            nlinarith
          nlinarith [hpos, hlog, hexp,
            Real.exp_pos (-(0:ℝ) * Real.log p)]
        calc GppCentreSeparation.primeDifference
              (GppConcreteSeparation.primeRealSet m) 0
            ≤ ∑ p ∈ GppConcreteSeparation.primeRealSet m,
                GppCentreSeparation.slopeCoeff p * (1 / 2) :=
              Finset.sum_le_sum hterm
          _ = (∑ p ∈ GppConcreteSeparation.primeRealSet m,
                GppCentreSeparation.slopeCoeff p) * (1 / 2) := by
              rw [Finset.sum_mul]
      rw [abs_le]
      constructor
      · linarith [hge]
      · exact hle
    nlinarith [hsep, hF]
  have hupper : ∑ p ∈ GppConcreteSeparation.primeRealSet m,
        GppCentreSeparation.slopeCoeff p ≤
      (4 + ε) * Real.sqrt m * Real.log m := by
    have h := hN₂ k₂
    rwa [← hk₂] at h
  have hden : 0 < Real.sqrt (m : ℝ) * Real.log m := by
    apply mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hm3))
    exact Real.log_pos (by exact_mod_cast hm3)
  rw [Real.dist_eq, abs_lt]
  constructor <;> rw [div_sub' _ _ _ hden.ne'] <;>
    rw [div_lt_iff₀ hden] <;> nlinarith [hlower, hupper, hden]

end GppSlopeRatio

#print axioms GppSlopeRatio.tendsto_slope_ratio_of_pntTheta

namespace GppTotalExcess

theorem exists_total_bound :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      (∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p) +
        (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
            ⌊Real.log m / Real.log 2⌋₊).filter
              (fun pk => pk.1 ^ pk.2 ≤ m),
          2 * pk.2 * (Real.log pk.1) ^ 2 /
            Real.sqrt (pk.1 ^ pk.2)) ≤
        K * (Real.log m) ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := GppMultiplicityExcess.exists_excess_bound
  refine ⟨K₀ + 4 * (1 + (Real.log 4 + 4)) + 1, ?_⟩
  intro m hm
  have hsquare := GppMertensExcess.square_excess_le
    (m := m) (by omega)
  have hhigher := hK₀ m hm
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [hsquare, hhigher, hlogm, hlog4,
    sq_nonneg (Real.log m - 1)]

end GppTotalExcess

#print axioms GppTotalExcess.exists_total_bound

namespace GppLambdaIdentification

open ArithmeticFunction

theorem lambda_term_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    Λ (p ^ k) * (2 * Real.log (p ^ k) / Real.sqrt (p ^ k)) =
      2 * k * (Real.log p) ^ 2 / Real.sqrt (p ^ k) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [Nat.cast_pow, Real.log_pow]
  field_simp
  ring

theorem lambda_term_prime {p : ℕ} (hp : p.Prime) :
    Λ p * (2 * Real.log p / Real.sqrt p) =
      GppCentreSeparation.slopeCoeff p := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  unfold GppCentreSeparation.slopeCoeff
  field_simp
  ring

theorem lambda_term_square {p : ℕ} (hp : p.Prime) :
    Λ (p ^ 2) * (2 * Real.log (p ^ 2) / Real.sqrt (p ^ 2)) =
      4 * (Real.log p) ^ 2 / p := by
  rw [lambda_term_prime_pow hp (by norm_num)]
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Nat.cast_pow, Real.sqrt_sq hppos.le]
  field_simp
  ring

end GppLambdaIdentification

#print axioms GppLambdaIdentification.lambda_term_prime_pow
#print axioms GppLambdaIdentification.lambda_term_prime
#print axioms GppLambdaIdentification.lambda_term_square

namespace GppLambdaSum

open ArithmeticFunction

theorem lambda_sum_le_of_reindex {m : ℕ} (hm : 2 ≤ m)
    (hreindex :
      ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) ≤
        (∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p) +
        ((∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p) +
          ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
              ⌊Real.log m / Real.log 2⌋₊).filter
                (fun pk => pk.1 ^ pk.2 ≤ m),
            2 * pk.2 * (Real.log pk.1) ^ 2 /
              Real.sqrt (pk.1 ^ pk.2))) :
    ∃ K : ℝ,
      ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) ≤
        (∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p) +
          K * (Real.log m) ^ 2 := by
  obtain ⟨K, hK⟩ := GppTotalExcess.exists_total_bound
  exact ⟨K, le_trans hreindex (by linarith [hK m hm])⟩

end GppLambdaSum

#print axioms GppLambdaSum.lambda_sum_le_of_reindex

namespace GppPNTPsiRoute

open Filter Topology ArithmeticFunction

def PNTPsi : Prop :=
  Tendsto
    (fun x : ℝ =>
      (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) / x)
    atTop (𝓝 1)

theorem pntTheta_of_psi_diff
    (hpsi : PNTPsi)
    (hdiff : Tendsto
      (fun x : ℝ =>
        ((∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
          Chebyshev.theta x) / x)
      atTop (𝓝 0)) :
    GppPNTInput.PNTTheta := by
  have hsub := hpsi.sub hdiff
  simp only [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp
  ring

end GppPNTPsiRoute

#print axioms GppPNTPsiRoute.pntTheta_of_psi_diff

namespace GppPsiThetaDiff

open Filter Topology ArithmeticFunction

theorem tendsto_diff_div_of_bound
    (hbound : ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
        Chebyshev.theta x| ≤
        K * Real.sqrt x * Real.log x) :
    Tendsto
      (fun x : ℝ =>
        ((∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
          Chebyshev.theta x) / x)
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hbound
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hxpos : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
    rw [div_le_iff₀ hxpos]
    calc |(∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
            Chebyshev.theta x|
        ≤ K * Real.sqrt x * Real.log x := hK x hx
      _ ≤ |K| * Real.sqrt x * Real.log x := by
          gcongr
          · positivity
          · exact Real.log_nonneg (by linarith)
          · exact le_abs_self K
      _ = (|K| * (Real.log x / Real.sqrt x)) * x := by
          field_simp
          rw [Real.sqrt_mul_self hxpos.le]
          ring
  · have hlog : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x)
        atTop (𝓝 0) := by
      have h := Real.isLittleO_log_id_atTop
      have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x)
          atTop atTop := Real.tendsto_sqrt_atTop
      have hcomp := h.comp_tendsto hsqrt
      have hdiv := hcomp.tendsto_div_nhds_zero
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.sqrt_eq_rpow]
      ring_nf
    simpa using tendsto_const_nhds.mul hlog

end GppPsiThetaDiff

#print axioms GppPsiThetaDiff.tendsto_diff_div_of_bound

namespace GppPsiThetaBound

open ArithmeticFunction

theorem diff_le_of_reindex
    (hreindex : ∀ x : ℝ, 2 ≤ x →
      (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
          Chebyshev.theta x ≤
        (Real.log x / Real.log 2) *
          Chebyshev.theta (Real.sqrt x)) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
        Chebyshev.theta x| ≤
        K * Real.sqrt x * Real.log x := by
  refine ⟨Real.log 4 / Real.log 2 + 1, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htheta : Chebyshev.theta (Real.sqrt x) ≤
      Real.log 4 * Real.sqrt x :=
    Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
  have hupper := hreindex x hx
  have hnonneg : 0 ≤ (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
      Chebyshev.theta x := by
    have hsum : Chebyshev.theta x ≤
        ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Nat.mem_primesLE] at hp
        simp only [Finset.mem_Ioc]
        exact ⟨hp.2.pos, hp.1⟩
      · intro d hd _
        simp only [Finset.mem_Ioc] at hd
        positivity
      · intro p hp
        simp only [Nat.mem_primesLE] at hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
    linarith
  rw [abs_of_nonneg hnonneg]
  calc (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
        Chebyshev.theta x
      ≤ (Real.log x / Real.log 2) *
          Chebyshev.theta (Real.sqrt x) := hupper
    _ ≤ (Real.log x / Real.log 2) *
          (Real.log 4 * Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left htheta
        positivity
    _ ≤ (Real.log 4 / Real.log 2 + 1) *
          Real.sqrt x * Real.log x := by
        have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
        field_simp
        nlinarith [hsqrt, hlogx, hlog2]

end GppPsiThetaBound

#print axioms GppPsiThetaBound.diff_le_of_reindex

namespace GppLambdaSupport

open ArithmeticFunction

theorem term_eq_zero_of_not_prime_pow {d : ℕ}
    (h : ¬ IsPrimePow d) :
    Λ d * (2 * Real.log d / Real.sqrt d) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]
  ring

theorem exists_prime_pow_of_term_ne_zero {d : ℕ}
    (h : Λ d * (2 * Real.log d / Real.sqrt d) ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ d = p ^ k := by
  have hΛ : Λ d ≠ 0 := fun h0 => h (by rw [h0]; ring)
  obtain ⟨p, k, hp, hk, hd⟩ :=
    ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ
  exact ⟨p, k, hp, hk, hd.symm⟩

end GppLambdaSupport

#print axioms GppLambdaSupport.term_eq_zero_of_not_prime_pow
#print axioms GppLambdaSupport.exists_prime_pow_of_term_ne_zero

namespace GppLambdaFinset

open ArithmeticFunction

theorem sum_eq_prime_pow_filter {m : ℕ} :
    ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d) =
      ∑ d ∈ (Finset.Ioc 0 m).filter IsPrimePow,
        Λ d * (2 * Real.log d / Real.sqrt d) := by
  rw [Finset.sum_filter_of_ne]
  intro d _ hne
  by_contra h
  exact hne (GppLambdaSupport.term_eq_zero_of_not_prime_pow h)

theorem psi_eq_theta_add_prime_pow_filter {m : ℕ} :
    (∑ d ∈ Finset.Ioc 0 m, Λ d) =
      Chebyshev.theta m +
        ∑ d ∈ (Finset.Ioc 0 m).filter
            (fun d => IsPrimePow d ∧ ¬ d.Prime), Λ d := by
  have hsplit : (Finset.Ioc 0 m).filter IsPrimePow =
      (Nat.primesLE m) ∪
        (Finset.Ioc 0 m).filter
          (fun d => IsPrimePow d ∧ ¬ d.Prime) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_union, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h0, hm⟩, hpp⟩
      by_cases hp : d.Prime
      · exact Or.inl ⟨hm, hp⟩
      · exact Or.inr ⟨⟨h0, hm⟩, hpp, hp⟩
    · rintro (⟨hm, hp⟩ | ⟨⟨h0, hm⟩, hpp, -⟩)
      · exact ⟨⟨hp.pos, hm⟩, hp.isPrimePow⟩
      · exact ⟨⟨h0, hm⟩, hpp⟩
  have hdisj : Disjoint (Nat.primesLE m)
      ((Finset.Ioc 0 m).filter
        (fun d => IsPrimePow d ∧ ¬ d.Prime)) := by
    rw [Finset.disjoint_left]
    intro d hd hd2
    simp only [Nat.mem_primesLE] at hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd2
    exact hd2.2.2 hd.2
  have hpsi : ∑ d ∈ Finset.Ioc 0 m, Λ d =
      ∑ d ∈ (Finset.Ioc 0 m).filter IsPrimePow, Λ d := by
    rw [Finset.sum_filter_of_ne]
    intro d _ hne
    by_contra h
    exact hne ((ArithmeticFunction.vonMangoldt_eq_zero_iff).2 h)
  rw [hpsi, hsplit, Finset.sum_union hdisj,
    Chebyshev.theta_eq_sum_primesLE_log]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Nat.mem_primesLE] at hp
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]

end GppLambdaFinset

#print axioms GppLambdaFinset.sum_eq_prime_pow_filter
#print axioms GppLambdaFinset.psi_eq_theta_add_prime_pow_filter

namespace GppPsiThetaPair

open ArithmeticFunction

theorem pair_sum_le {m : ℕ} :
    ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 2
        ⌊Real.log m / Real.log 2⌋₊).filter
          (fun pk => pk.1 ^ pk.2 ≤ m), Real.log pk.1 ≤
      (⌊Real.log m / Real.log 2⌋₊ + 1) *
        Chebyshev.theta m := by
  rw [Finset.sum_filter]
  calc (∑ pk ∈ Nat.primesLE m ×ˢ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        if pk.1 ^ pk.2 ≤ m then Real.log pk.1 else 0)
      ≤ ∑ pk ∈ Nat.primesLE m ×ˢ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊, Real.log pk.1 := by
        apply Finset.sum_le_sum
        intro pk hpk
        split_ifs with h
        · exact le_rfl
        · have hp : pk.1.Prime :=
            (Nat.mem_primesLE.1 (Finset.mem_product.1 hpk).1).2
          exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    _ = (Finset.Icc 2 ⌊Real.log m / Real.log 2⌋₊).card *
          Chebyshev.theta m := by
        rw [Finset.sum_product_right,
          Chebyshev.theta_eq_sum_primesLE_log]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊Real.log m / Real.log 2⌋₊ + 1) *
          Chebyshev.theta m := by
        have hcard :
            (Finset.Icc 2 ⌊Real.log m / Real.log 2⌋₊).card ≤
              ⌊Real.log m / Real.log 2⌋₊ + 1 := by
          rw [Nat.card_Icc]
          omega
        have htheta : 0 ≤ Chebyshev.theta m := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          apply Finset.sum_nonneg
          intro p hp
          have hpprime := (Nat.mem_primesLE.1 hp).2
          exact Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
        nlinarith [hcard, htheta]

end GppPsiThetaPair

#print axioms GppPsiThetaPair.pair_sum_le

namespace GppPsiThetaDischarge

open Filter Topology ArithmeticFunction

theorem bound : ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
      Chebyshev.theta x| ≤
      K * Real.sqrt x * Real.log x := by
  refine ⟨2, ?_⟩
  intro x hx
  have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (x := x) (by linarith)
  simpa [Chebyshev.psi] using h

theorem tendsto_diff_div :
    Tendsto
      (fun x : ℝ =>
        ((∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
          Chebyshev.theta x) / x)
      atTop (𝓝 0) :=
  GppPsiThetaDiff.tendsto_diff_div_of_bound bound

end GppPsiThetaDischarge

#print axioms GppPsiThetaDischarge.bound
#print axioms GppPsiThetaDischarge.tendsto_diff_div

namespace GppPNTPsiTheta

theorem pntTheta_of_pntPsi
    (hpsi : GppPNTPsiRoute.PNTPsi) :
    GppPNTInput.PNTTheta :=
  GppPNTPsiRoute.pntTheta_of_psi_diff hpsi
    GppPsiThetaDischarge.tendsto_diff_div

end GppPNTPsiTheta

#print axioms GppPNTPsiTheta.pntTheta_of_pntPsi

namespace GppLambdaPairReindex

open ArithmeticFunction

theorem sum_eq_pair_sum {m : ℕ} :
    ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d) =
      ∑ k ∈ Finset.Icc 1
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Λ (p ^ k) *
            (2 * Real.log (p ^ k) /
              Real.sqrt (p ^ k)) := by
  rw [GppLambdaFinset.sum_eq_prime_pow_filter]
  exact Chebyshev.sum_PrimePow_eq_sum_sum
    (fun d => Λ d * (2 * Real.log d / Real.sqrt d))
    (Nat.cast_nonneg m)

end GppLambdaPairReindex

#print axioms GppLambdaPairReindex.sum_eq_pair_sum

namespace GppLambdaPairTerms

open ArithmeticFunction

theorem pair_sum_eq {m : ℕ} :
    ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d) =
      ∑ k ∈ Finset.Icc 1
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k) := by
  rw [GppLambdaPairReindex.sum_eq_pair_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro p hp
  have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
  have hkpos : 0 < k := (Finset.mem_Icc.1 hk).1
  exact GppLambdaIdentification.lambda_term_prime_pow
    hpprime hkpos

end GppLambdaPairTerms

#print axioms GppLambdaPairTerms.pair_sum_eq

namespace GppLambdaPairSplit

open ArithmeticFunction

theorem sum_eq_prime_add_excess {m : ℕ} (hm : 2 ≤ m) :
    ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d) =
      (∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p) +
      ∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k) := by
  rw [GppLambdaPairTerms.pair_sum_eq]
  have hN : 1 ≤ ⌊Real.log m / Real.log 2⌋₊ := by
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log 2 ≤ Real.log m := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hm
    simpa using this
  rw [← Finset.sum_Icc_succ_top hN]
  congr 1
  · apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc,
        Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨h0, hm'⟩, hp⟩
        refine ⟨?_, hp⟩
        have hfloor : (p : ℝ) ≤ m := by
          have := Nat.le_of_lt_add_one (Nat.lt_floor_add_one _)
          simp at this
          have hp' : (p : ℝ) ≤
              (m : ℝ) ^ ((1 : ℝ) / 1) := by
            exact le_trans (by exact_mod_cast hm') this
          simpa using hp'
        exact_mod_cast hfloor
      · rintro ⟨hm', hp⟩
        refine ⟨⟨hp.pos, ?_⟩, hp⟩
        apply Nat.le_floor
        simp
        exact_mod_cast hm'
    · intro p hp
      have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
      unfold GppCentreSeparation.slopeCoeff
      field_simp
      ring
  · apply Finset.sum_congr rfl
    intro k _
    rfl

end GppLambdaPairSplit

#print axioms GppLambdaPairSplit.sum_eq_prime_add_excess

namespace GppLambdaExcessBound

open ArithmeticFunction

theorem lambda_sum_le_of_excess_subset
    (hsubset : ∀ m : ℕ, 2 ≤ m →
      (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k)) ≤
      (∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p) +
        (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
            ⌊Real.log m / Real.log 2⌋₊).filter
              (fun pk => pk.1 ^ pk.2 ≤ m),
          2 * pk.2 * (Real.log pk.1) ^ 2 /
            Real.sqrt (pk.1 ^ pk.2))) :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) ≤
        (∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) +
          K * (Real.log m) ^ 2 := by
  obtain ⟨K, hK⟩ := GppTotalExcess.exists_total_bound
  refine ⟨K, ?_⟩
  intro m hm
  rw [GppLambdaPairSplit.sum_eq_prime_add_excess hm]
  have hexcess := hsubset m hm
  have htotal := hK m hm
  linarith

end GppLambdaExcessBound

#print axioms GppLambdaExcessBound.lambda_sum_le_of_excess_subset

namespace GppLambdaSquareSubset

theorem square_sum_le {m : ℕ} :
    ∑ p ∈ (Finset.Ioc 0
        ⌊(m : ℝ) ^ ((1 : ℝ) / 2)⌋₊).filter Nat.Prime,
      2 * 2 * (Real.log p) ^ 2 /
        Real.sqrt (p ^ 2) ≤
    ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hple : p ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / 2)⌋₊ :=
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    refine Nat.mem_primesLE.2 ⟨?_, hpprime⟩
    by_contra hgt
    push_neg at hgt
    have hsqrt : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ m := by
      by_cases hm : (m : ℝ) ≤ 1
      · have : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 := by
          apply Real.rpow_le_one (Nat.cast_nonneg m) hm
          norm_num
        by_cases hm0 : m = 0
        · simp [hm0]
        · have : (1 : ℝ) ≤ m := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
          linarith
      · push_neg at hm
        have h := Real.rpow_le_rpow_of_exponent_le hm.le
          (show (1 : ℝ) / 2 ≤ 1 by norm_num)
        simpa using h
    have hp_le : (p : ℝ) ≤ m := by
      exact le_trans (by exact_mod_cast hple)
        (le_trans (Nat.floor_le (by positivity)) hsqrt)
    have : (m : ℝ) < p := by exact_mod_cast hgt
    linarith
  · intro p hp _
    have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
    positivity
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    rw [Nat.cast_pow, Real.sqrt_sq hppos.le]
    field_simp
    ring_nf

end GppLambdaSquareSubset

#print axioms GppLambdaSquareSubset.square_sum_le

namespace GppLambdaHigherSubset

theorem higher_sum_le_of_injection {m : ℕ}
    (hinj : (∑ k ∈ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k)) ≤
      ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2)) :
    (∑ k ∈ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k)) ≤
      ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2) := hinj

end GppLambdaHigherSubset

#print axioms GppLambdaHigherSubset.higher_sum_le_of_injection

namespace GppLambdaHigherInjection

theorem higher_sum_le {m : ℕ} :
    (∑ k ∈ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k)) ≤
      ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        2 * pk.2 * (Real.log pk.1) ^ 2 /
          Real.sqrt (pk.1 ^ pk.2) := by
  rw [Finset.sum_filter]
  rw [Finset.sum_product_right]
  apply Finset.sum_le_sum
  intro k hk
  have hk3 : 3 ≤ k := (Finset.mem_Icc.1 hk).1
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hple : p ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊ :=
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    refine Nat.mem_primesLE.2 ⟨?_, hpprime⟩
    by_contra hgt
    push_neg at hgt
    have hroot : (m : ℝ) ^ ((1 : ℝ) / k) ≤ m := by
      by_cases hm : (m : ℝ) ≤ 1
      · have h1 : (m : ℝ) ^ ((1 : ℝ) / k) ≤ 1 := by
          apply Real.rpow_le_one (Nat.cast_nonneg m) hm
          positivity
        by_cases hm0 : m = 0
        · simp [hm0]
        · have : (1 : ℝ) ≤ m := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
          linarith
      · push_neg at hm
        have h := Real.rpow_le_rpow_of_exponent_le hm.le
          (show (1 : ℝ) / k ≤ 1 by
            rw [div_le_one (by positivity)]
            exact_mod_cast hk3.trans' (by norm_num))
        simpa using h
    have hp_le : (p : ℝ) ≤ m :=
      le_trans (by exact_mod_cast hple)
        (le_trans (Nat.floor_le (by positivity)) hroot)
    have : (m : ℝ) < p := by exact_mod_cast hgt
    linarith
  · intro p hp _
    by_cases hpk : p ^ k ≤ m
    · simp [hpk]
      positivity
    · simp [hpk]
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hple : p ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊ :=
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    have hpk : p ^ k ≤ m := by
      by_contra hgt
      push_neg at hgt
      have hroot : (m : ℝ) ^ ((1 : ℝ) / k) < p := by
        rw [Real.rpow_lt_iff_left (Nat.cast_nonneg m)
          (by positivity)]
        · have : (m : ℝ) < p ^ k := by exact_mod_cast hgt
          convert this using 1
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul (by positivity)]
          field_simp
        · positivity
      have hp_le : (p : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k) :=
        le_trans (by exact_mod_cast hple)
          (Nat.floor_le (by positivity))
      linarith
    simp [hpk]

end GppLambdaHigherInjection

#print axioms GppLambdaHigherInjection.higher_sum_le

namespace GppLambdaExcessAssembly

open ArithmeticFunction

theorem excess_subset {m : ℕ} (hm : 2 ≤ m) :
    (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          2 * k * (Real.log p) ^ 2 /
            Real.sqrt (p ^ k)) ≤
      (∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p) +
        (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 3
            ⌊Real.log m / Real.log 2⌋₊).filter
              (fun pk => pk.1 ^ pk.2 ≤ m),
          2 * pk.2 * (Real.log pk.1) ^ 2 /
            Real.sqrt (pk.1 ^ pk.2)) := by
  have hN : 2 ≤ ⌊Real.log m / Real.log 2⌋₊ := by
    by_cases hm4 : 4 ≤ m
    · rw [Nat.le_floor_iff]
      · rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hlog : Real.log 4 ≤ Real.log m := by
          apply Real.log_le_log (by norm_num)
          exact_mod_cast hm4
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith
      · positivity
    · interval_cases m
      · norm_num
      · norm_num
  rw [← Finset.sum_Icc_succ_top hN]
  have hsquare := GppLambdaSquareSubset.square_sum_le (m := m)
  have hhigher := GppLambdaHigherInjection.higher_sum_le (m := m)
  linarith

theorem lambda_sum_le :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) ≤
        (∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) +
          K * (Real.log m) ^ 2 :=
  GppLambdaExcessBound.lambda_sum_le_of_excess_subset
    (fun m hm => excess_subset hm)

end GppLambdaExcessAssembly

#print axioms GppLambdaExcessAssembly.excess_subset
#print axioms GppLambdaExcessAssembly.lambda_sum_le

namespace GppLambdaLower

open ArithmeticFunction

theorem prime_slope_le_lambda_sum {m : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p ≤
      ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d) := by
  rw [GppLambdaPairSplit.sum_eq_prime_add_excess hm]
  have hexcess :
      0 ≤ ∑ k ∈ Finset.Icc 2
            ⌊Real.log m / Real.log 2⌋₊,
          ∑ p ∈ (Finset.Ioc 0
              ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
            2 * k * (Real.log p) ^ 2 /
              Real.sqrt (p ^ k) := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro p _
    positivity
  linarith

end GppLambdaLower

#print axioms GppLambdaLower.prime_slope_le_lambda_sum

namespace GppLambdaRatio

open Filter Topology ArithmeticFunction

theorem tendsto_lambda_ratio_of_pntTheta
    (h : GppPNTInput.PNTTheta)
    (hexcess : Tendsto
      (fun m : ℕ => (Real.log m) ^ 2 /
        (Real.sqrt m * Real.log m)) atTop (𝓝 0)) :
    Tendsto
      (fun m : ℕ =>
        (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt m * Real.log m))
      atTop (𝓝 4) := by
  obtain ⟨K, hK⟩ := GppLambdaExcessAssembly.lambda_sum_le
  have hslope := GppSlopeRatio.tendsto_slope_ratio_of_pntTheta h
  rw [Metric.tendsto_atTop] at hslope ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hslope (ε / 2) (by linarith)
  have hexcess' : Tendsto
      (fun m : ℕ => K * ((Real.log m) ^ 2 /
        (Real.sqrt m * Real.log m))) atTop (𝓝 0) := by
    simpa using hexcess.const_mul K
  rw [Metric.tendsto_atTop] at hexcess'
  obtain ⟨N₂, hN₂⟩ := hexcess' (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 3, ?_⟩
  intro m hm
  have hm1 : N₁ ≤ m :=
    le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hm
  have hm2 : N₂ ≤ m :=
    le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hm
  have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
  have hden : 0 < Real.sqrt m * Real.log m := by
    apply mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hm3.trans' (by norm_num)))
    apply Real.log_pos
    exact_mod_cast hm3.trans' (by norm_num)
  have hprimeSet :
      (∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p) =
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      exact_mod_cast hab
  have hlower := GppLambdaLower.prime_slope_le_lambda_sum
    (m := m) (by omega)
  have hupper := hK m (by omega)
  have hslope' := hN₁ m hm1
  have hexcess'' := hN₂ m hm2
  rw [dist_eq_norm, Real.norm_eq_abs] at hslope' hexcess'' ⊢
  rw [hprimeSet] at hslope'
  have hdiff_lower :
      (∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) /
          (Real.sqrt m * Real.log m) - 4 ≤
        (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt m * Real.log m) - 4 := by
    have := div_le_div_of_nonneg_right hlower hden.le
    linarith
  have hdiff_upper :
      (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt m * Real.log m) - 4 ≤
        ((∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) /
          (Real.sqrt m * Real.log m) - 4) +
          K * ((Real.log m) ^ 2 /
            (Real.sqrt m * Real.log m)) := by
    have hdiv := div_le_div_of_nonneg_right hupper hden.le
    rw [add_div] at hdiv
    have hKdiv : K * (Real.log m) ^ 2 /
        (Real.sqrt m * Real.log m) =
        K * ((Real.log m) ^ 2 /
          (Real.sqrt m * Real.log m)) := by ring
    rw [hKdiv] at hdiv
    linarith
  rw [abs_lt] at hslope' hexcess'' ⊢
  constructor <;> linarith

end GppLambdaRatio

#print axioms GppLambdaRatio.tendsto_lambda_ratio_of_pntTheta

namespace GppLambdaRatioDischarge

open Filter Topology ArithmeticFunction

theorem excess_ratio_tendsto_zero :
    Tendsto
      (fun m : ℕ => (Real.log m) ^ 2 /
        (Real.sqrt m * Real.log m)) atTop (𝓝 0) := by
  have h := GppPrimePowerExcess.log_sq_div_sqrt_log_tendsto_zero.comp
    tendsto_natCast_atTop_atTop
  simpa using h

theorem tendsto_lambda_ratio_of_pntTheta
    (h : GppPNTInput.PNTTheta) :
    Tendsto
      (fun m : ℕ =>
        (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt m * Real.log m))
      atTop (𝓝 4) :=
  GppLambdaRatio.tendsto_lambda_ratio_of_pntTheta h
    excess_ratio_tendsto_zero

end GppLambdaRatioDischarge

#print axioms GppLambdaRatioDischarge.excess_ratio_tendsto_zero
#print axioms GppLambdaRatioDischarge.tendsto_lambda_ratio_of_pntTheta

namespace GppLambdaSeparation

theorem separation_of_pntTheta
    (h : GppPNTInput.PNTTheta) {a : ℝ} (ha : a < 4) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| :=
  GppPNTInput.separation_of_pntTheta h ha

end GppLambdaSeparation

#print axioms GppLambdaSeparation.separation_of_pntTheta

namespace GppLambdaSandwich

open ArithmeticFunction

theorem exists_sandwich :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      (∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) ≤
        ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) ∧
      (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) ≤
        (∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) +
          K * (Real.log m) ^ 2 := by
  obtain ⟨K, hK⟩ := GppLambdaExcessAssembly.lambda_sum_le
  exact ⟨K, fun m hm =>
    ⟨GppLambdaLower.prime_slope_le_lambda_sum hm, hK m hm⟩⟩

end GppLambdaSandwich

#print axioms GppLambdaSandwich.exists_sandwich

namespace GppLambdaPsiRatio

open Filter Topology ArithmeticFunction

theorem tendsto_lambda_ratio_of_pntPsi
    (h : GppPNTPsiRoute.PNTPsi) :
    Tendsto
      (fun m : ℕ =>
        (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt m * Real.log m))
      atTop (𝓝 4) :=
  GppLambdaRatioDischarge.tendsto_lambda_ratio_of_pntTheta
    (GppPNTPsiTheta.pntTheta_of_pntPsi h)

end GppLambdaPsiRatio

#print axioms GppLambdaPsiRatio.tendsto_lambda_ratio_of_pntPsi

namespace GppChebyshevCoefficient

theorem separation_all_lt_four_log_two {a : ℝ}
    (ha : a < 4 * Real.log 2) :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| := by
  exact GppAbelSeparation.exists_separation ha

end GppChebyshevCoefficient

#print axioms GppChebyshevCoefficient.separation_all_lt_four_log_two

namespace GppChebyshevUpper

theorem theta_le_log_four_mul {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x hx

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

end GppChebyshevUpper

#print axioms GppChebyshevUpper.theta_le_log_four_mul
#print axioms GppChebyshevUpper.log_four_eq

namespace GppChebyshevSlopeUpper

theorem slope_upper {a : ℝ} (ha : 8 * Real.log 2 < a) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      ∑ p ∈ GppConcreteSeparation.primeRealSet (N₀ + k),
          GppCentreSeparation.slopeCoeff p ≤
        a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  obtain ⟨c, hc1, hac⟩ :
      ∃ c : ℝ, Real.log 4 < c ∧ 4 * c < a := by
    obtain ⟨c, h1, h2⟩ := exists_between
      (show Real.log 4 < a / 4 by
        rw [GppChebyshevUpper.log_four_eq]; linarith)
    exact ⟨c, h1, by linarith⟩
  set A := max (Real.exp 2) 2 with hAdef
  set E := ∫ t in Set.Ioc (2 : ℝ) A,
      deriv GppPartialSummation.slopeWeight t *
        Chebyshev.theta t with hEdef
  have hA2 : 2 ≤ A := le_max_right _ _
  have hAexp : Real.exp 2 ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  have hslope : ∀ m : ℕ, A ≤ m →
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p ≤
        4 * c * Real.sqrt m * (Real.log m - 2) +
          (c * (A * GppPartialSummation.slopeWeight A -
            4 * Real.sqrt A * (Real.log A - 2)) - E) :=
    fun m hm => GppSlopeUpper.slope_le_of_theta_upper
      hApos hA2 hm hAexp
      (by
        by_contra h1
        interval_cases m
        norm_num at hm
        linarith)
      (fun t ht => le_trans
        (GppChebyshevUpper.theta_le_log_four_mul
          (le_trans hApos.le ht))
        (mul_le_mul_of_nonneg_right hc1.le
          (le_trans hApos.le ht)))
      le_rfl
  set C := c * (A * GppPartialSummation.slopeWeight A -
    4 * Real.sqrt A * (Real.log A - 2)) - E with hCdef
  have hgap : 0 < a - 4 * c := by linarith
  refine ⟨⌈max (max A 1)
      (Real.exp ((|C| + 1) / (a - 4 * c)))⌉₊, ?_⟩
  intro k
  set m := ⌈max (max A 1)
      (Real.exp ((|C| + 1) / (a - 4 * c)))⌉₊ + k with hmdef
  have hmA : A ≤ m := by
    calc A ≤ max (max A 1)
          (Real.exp ((|C| + 1) / (a - 4 * c))) :=
        le_trans (le_max_left A 1) (le_max_left _ _)
      _ ≤ ⌈max (max A 1)
            (Real.exp ((|C| + 1) / (a - 4 * c)))⌉₊ :=
        Nat.le_ceil _
      _ ≤ m := Nat.le_add_right _ _
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 : (1 : ℝ) ≤ max (max A 1)
        (Real.exp ((|C| + 1) / (a - 4 * c))) :=
      le_trans (le_max_right A 1) (le_max_left _ _)
    have h2 : max (max A 1)
        (Real.exp ((|C| + 1) / (a - 4 * c))) ≤ m := by
      calc max (max A 1)
            (Real.exp ((|C| + 1) / (a - 4 * c)))
          ≤ ⌈max (max A 1)
              (Real.exp ((|C| + 1) / (a - 4 * c)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := Nat.le_add_right _ _
    exact le_trans h1 h2
  have hlog : (|C| + 1) / (a - 4 * c) ≤ Real.log m := by
    have h1 : Real.exp ((|C| + 1) / (a - 4 * c)) ≤ m := by
      calc Real.exp ((|C| + 1) / (a - 4 * c))
          ≤ max (max A 1)
              (Real.exp ((|C| + 1) / (a - 4 * c))) :=
            le_max_right _ _
        _ ≤ ⌈max (max A 1)
              (Real.exp ((|C| + 1) / (a - 4 * c)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := Nat.le_add_right _ _
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hsqrt : 1 ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hlogpos : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hCbound : C ≤ (a - 4 * c) *
      Real.sqrt m * Real.log m := by
    have h1 : |C| + 1 ≤
        (a - 4 * c) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlog
      linarith
    have h2 : (a - 4 * c) * Real.log m ≤
        (a - 4 * c) * Real.sqrt m * Real.log m := by
      have h3 : (a - 4 * c) * Real.log m ≥ 0 :=
        mul_nonneg hgap.le hlogpos
      nlinarith [h3, hsqrt]
    have h4 : C ≤ |C| := le_abs_self C
    linarith
  have hmain := hslope m hmA
  have hcoef : 4 * c * Real.sqrt m * (Real.log m - 2) ≤
      4 * c * Real.sqrt m * Real.log m := by
    have hcpos : 0 < c :=
      lt_trans (Real.log_pos (by norm_num)) hc1
    have h1 : 0 ≤ 4 * c * Real.sqrt m :=
      mul_nonneg (mul_nonneg (by norm_num) hcpos.le)
        (Real.sqrt_nonneg _)
    nlinarith [h1]
  dsimp [C] at hCbound
  calc ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p
      ≤ 4 * c * Real.sqrt m * (Real.log m - 2) +
          (c * (A * GppPartialSummation.slopeWeight A -
            4 * Real.sqrt A * (Real.log A - 2)) - E) := hmain
    _ ≤ 4 * c * Real.sqrt m * Real.log m +
          (a - 4 * c) * Real.sqrt m * Real.log m := by
        linarith [hcoef, hCbound]
    _ = a * Real.sqrt m * Real.log m := by ring

end GppChebyshevSlopeUpper

#print axioms GppChebyshevSlopeUpper.slope_upper

namespace GppChebyshevWindow

theorem coefficient_window {a b : ℝ}
    (ha : a < 4 * Real.log 2) (hb : 8 * Real.log 2 < b) :
    (∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ|) ∧
    ∃ N₀ : ℕ, ∀ k : ℕ,
      ∑ p ∈ GppConcreteSeparation.primeRealSet (N₀ + k),
          GppCentreSeparation.slopeCoeff p ≤
        b * Real.sqrt (N₀ + k) * Real.log (N₀ + k) :=
  ⟨GppChebyshevCoefficient.separation_all_lt_four_log_two ha,
    GppChebyshevSlopeUpper.slope_upper hb⟩

end GppChebyshevWindow

#print axioms GppChebyshevWindow.coefficient_window

namespace GppLambdaChebyshevUpper

open ArithmeticFunction

theorem lambda_upper {b : ℝ} (hb : 8 * Real.log 2 < b) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) ≤
        b * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  obtain ⟨c, hc1, hcb⟩ :
      ∃ c : ℝ, 8 * Real.log 2 < c ∧ c < b := by
    obtain ⟨c, h1, h2⟩ := exists_between hb
    exact ⟨c, h1, h2⟩
  obtain ⟨N₁, hN₁⟩ :=
    GppChebyshevSlopeUpper.slope_upper hc1
  obtain ⟨K, hK⟩ := GppLambdaSandwich.exists_sandwich
  have hgap : 0 < b - c := by linarith
  refine ⟨max N₁
      ⌈Real.exp ((|K| + 1) / (b - c))⌉₊, ?_⟩
  intro k
  set m := max N₁
      ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ + k with hmdef
  have hmN₁ : N₁ ≤ m :=
    le_trans (Nat.le_add_right _ _)
      (Nat.add_le_add_right (le_max_left _ _) k)
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₁ + k₁ :=
    ⟨m - N₁, by omega⟩
  have hslope :
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p ≤
        c * Real.sqrt m * Real.log m := by
    rw [hk₁]
    exact hN₁ k₁
  have hprime_eq :
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p =
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact_mod_cast hxy
  have hm2 : 2 ≤ m := by
    have h1 : (1 : ℝ) < Real.exp ((|K| + 1) / (b - c)) := by
      apply Real.one_lt_exp_iff.2
      positivity
    have h2 : 2 ≤ ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ := by
      rw [Nat.le_ceil_iff]
      norm_num
      linarith
    calc 2 ≤ ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ := h2
      _ ≤ max N₁ ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ :=
        le_max_right _ _
      _ ≤ m := Nat.le_add_right _ _
  have hlambda := (hK m hm2).2
  have hlog : (|K| + 1) / (b - c) ≤ Real.log m := by
    have h1 : Real.exp ((|K| + 1) / (b - c)) ≤ m := by
      calc Real.exp ((|K| + 1) / (b - c))
          ≤ ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ :=
            Nat.le_ceil _
        _ ≤ max N₁ ⌈Real.exp ((|K| + 1) / (b - c))⌉₊ :=
            le_max_right _ _
        _ ≤ m := Nat.le_add_right _ _
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by norm_num) hm2
  have hsqrt : 1 ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hlogpos : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hKbound : K * (Real.log m) ^ 2 ≤
      (b - c) * Real.sqrt m * Real.log m := by
    have h1 : |K| + 1 ≤ (b - c) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlog
      linarith
    have h2 : K * Real.log m ≤ (b - c) * Real.sqrt m := by
      have h3 : K ≤ |K| := le_abs_self K
      have h4 : (b - c) ≤ (b - c) * Real.sqrt m := by
        nlinarith [hgap, hsqrt]
      nlinarith [h1, h3, h4, hlogpos]
    have h5 : K * (Real.log m) ^ 2 =
        (K * Real.log m) * Real.log m := by ring
    rw [h5]
    have h6 : (b - c) * Real.sqrt m * Real.log m =
        ((b - c) * Real.sqrt m) * Real.log m := by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right h2 hlogpos
  calc (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d))
      ≤ (∑ p ∈ Nat.primesLE m,
            GppCentreSeparation.slopeCoeff p) +
          K * (Real.log m) ^ 2 := hlambda
    _ ≤ c * Real.sqrt m * Real.log m +
          (b - c) * Real.sqrt m * Real.log m := by
        rw [← hprime_eq]
        linarith [hslope, hKbound]
    _ = b * Real.sqrt m * Real.log m := by ring

end GppLambdaChebyshevUpper

#print axioms GppLambdaChebyshevUpper.lambda_upper

namespace GppLambdaChebyshevLower

open ArithmeticFunction

theorem lambda_lower {a : ℝ} (ha : a < 4 * Real.log 2) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) ≤
        ∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d) := by
  obtain ⟨c, hac, hclog⟩ :
      ∃ c : ℝ, a / 4 < c ∧ c < Real.log 2 := by
    obtain ⟨c, h1, h2⟩ := exists_between
      (show a / 4 < Real.log 2 by linarith)
    exact ⟨c, h1, h2⟩
  obtain ⟨A, E, hA⟩ :=
    GppAbelEventual.exists_slope_eventually hclog
  have hgap : 0 < 4 * c - a := by linarith
  refine ⟨⌈max (max A 2)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊, ?_⟩
  intro k
  set m := ⌈max (max A 2)
      (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ + k with hmdef
  have hmA : A ≤ m := by
    calc A ≤ max (max A 2)
          (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
        le_trans (le_max_left A 2) (le_max_left _ _)
      _ ≤ ⌈max (max A 2)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
        Nat.le_ceil _
      _ ≤ m := Nat.le_add_right _ _
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ max (max A 2)
        (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
      le_trans (le_max_right A 2) (le_max_left _ _)
    have h2 : max (max A 2)
        (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) ≤ m := by
      calc max (max A 2)
            (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))
          ≤ ⌈max (max A 2)
              (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := Nat.le_add_right _ _
    exact_mod_cast le_trans h1 h2
  have hlog : (8 * c + |E| + 1) / (4 * c - a) ≤
      Real.log m := by
    have h1 : Real.exp ((8 * c + |E| + 1) / (4 * c - a)) ≤ m := by
      calc Real.exp ((8 * c + |E| + 1) / (4 * c - a))
          ≤ max (max A 2)
              (Real.exp ((8 * c + |E| + 1) / (4 * c - a))) :=
            le_max_right _ _
        _ ≤ ⌈max (max A 2)
              (Real.exp ((8 * c + |E| + 1) / (4 * c - a)))⌉₊ :=
            Nat.le_ceil _
        _ ≤ m := Nat.le_add_right _ _
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by norm_num) hm2
  have hsqrt : 1 ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]
    exact hm1
  have hlogpos : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hmain := hA m hmA
  have hlambda := GppLambdaLower.prime_slope_le_lambda_sum hm2
  have hprime_eq :
      ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p =
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p := by
    unfold GppConcreteSeparation.primeRealSet
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact_mod_cast hxy
  have hbound : a * Real.sqrt m * Real.log m ≤
      4 * c * Real.sqrt m * (Real.log m - 2) - E := by
    have h1 : 8 * c + |E| + 1 ≤
        (4 * c - a) * Real.log m := by
      rw [div_le_iff₀ hgap] at hlog
      linarith
    have h2 : (4 * c - a) * Real.log m ≤
        (4 * c - a) * Real.sqrt m * Real.log m := by
      have h3 : 0 ≤ (4 * c - a) * Real.log m :=
        mul_nonneg hgap.le hlogpos
      nlinarith [h3, hsqrt]
    have h3 : E ≤ |E| := le_abs_self E
    have h4 : 8 * c * Real.sqrt m ≤
        8 * c + (4 * c - a) * Real.sqrt m * Real.log m := by
      nlinarith [h1, h2, h3, hsqrt, hlogpos]
    nlinarith [h1, h2, h3, h4]
  calc a * Real.sqrt m * Real.log m
      ≤ 4 * c * Real.sqrt m * (Real.log m - 2) - E := hbound
    _ ≤ ∑ p ∈ GppConcreteSeparation.primeRealSet m,
          GppCentreSeparation.slopeCoeff p := hmain
    _ = ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p := hprime_eq
    _ ≤ ∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d) := hlambda

end GppLambdaChebyshevLower

#print axioms GppLambdaChebyshevLower.lambda_lower

namespace GppLambdaChebyshevWindow

open ArithmeticFunction

theorem lambda_window {a b : ℝ}
    (ha : a < 4 * Real.log 2) (hb : 8 * Real.log 2 < b) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      a * Real.sqrt (N₀ + k) * Real.log (N₀ + k) ≤
        (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) ∧
      (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) ≤
        b * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  obtain ⟨N₁, hN₁⟩ := GppLambdaChebyshevLower.lambda_lower ha
  obtain ⟨N₂, hN₂⟩ := GppLambdaChebyshevUpper.lambda_upper hb
  refine ⟨max N₁ N₂, ?_⟩
  intro k
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, max N₁ N₂ + k = N₁ + k₁ :=
    ⟨max N₁ N₂ + k - N₁, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, max N₁ N₂ + k = N₂ + k₂ :=
    ⟨max N₁ N₂ + k - N₂, by omega⟩
  constructor
  · rw [hk₁]
    exact hN₁ k₁
  · rw [hk₂]
    exact hN₂ k₂

end GppLambdaChebyshevWindow

#print axioms GppLambdaChebyshevWindow.lambda_window

namespace GppLambdaRatioChebyshev

open ArithmeticFunction

theorem ratio_window {a b : ℝ}
    (ha : a < 4 * Real.log 2) (hb : 8 * Real.log 2 < b) :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      a ≤ (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt (N₀ + k) * Real.log (N₀ + k)) ∧
      (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt (N₀ + k) * Real.log (N₀ + k)) ≤ b := by
  obtain ⟨N₀, hN₀⟩ :=
    GppLambdaChebyshevWindow.lambda_window ha hb
  refine ⟨max N₀ 2, ?_⟩
  intro k
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, max N₀ 2 + k = N₀ + k₀ :=
    ⟨max N₀ 2 + k - N₀, by omega⟩
  have hm2 : 2 ≤ max N₀ 2 + k := by omega
  have hpos : 0 < Real.sqrt (max N₀ 2 + k) *
      Real.log (max N₀ 2 + k) := by
    apply mul_pos
    · apply Real.sqrt_pos.2
      exact_mod_cast lt_of_lt_of_le (by norm_num) hm2
    · apply Real.log_pos
      exact_mod_cast lt_of_lt_of_le (by norm_num) hm2
  obtain ⟨hlow, hup⟩ := hN₀ k₀
  rw [← hk₀] at hlow hup
  constructor
  · rw [le_div_iff₀ hpos]
    calc a * (Real.sqrt (max N₀ 2 + k) *
            Real.log (max N₀ 2 + k))
        = a * Real.sqrt (max N₀ 2 + k) *
            Real.log (max N₀ 2 + k) := by ring
      _ ≤ ∑ d ∈ Finset.Ioc 0 (max N₀ 2 + k),
            Λ d * (2 * Real.log d / Real.sqrt d) := hlow
  · rw [div_le_iff₀ hpos]
    calc (∑ d ∈ Finset.Ioc 0 (max N₀ 2 + k),
            Λ d * (2 * Real.log d / Real.sqrt d))
        ≤ b * Real.sqrt (max N₀ 2 + k) *
            Real.log (max N₀ 2 + k) := hup
      _ = b * (Real.sqrt (max N₀ 2 + k) *
            Real.log (max N₀ 2 + k)) := by ring

end GppLambdaRatioChebyshev

#print axioms GppLambdaRatioChebyshev.ratio_window

namespace GppLambdaRatioConcrete

open ArithmeticFunction

theorem ratio_two_six :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      2 ≤ (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt (N₀ + k) * Real.log (N₀ + k)) ∧
      (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) /
          (Real.sqrt (N₀ + k) * Real.log (N₀ + k)) ≤ 6 := by
  apply GppLambdaRatioChebyshev.ratio_window
  · have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  · have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith

end GppLambdaRatioConcrete

#print axioms GppLambdaRatioConcrete.ratio_two_six

namespace GppSeparationConcrete

theorem separation_two :
    ∃ N₀ : ℕ, ∀ k : ℕ, ∀ σ : ℝ,
      2 * Real.sqrt (N₀ + k) * Real.log (N₀ + k) *
          |σ - 1 / 2| ≤
        |GppCentreSeparation.primeDifference
          (GppConcreteSeparation.primeRealSet (N₀ + k)) σ| := by
  apply GppChebyshevCoefficient.separation_all_lt_four_log_two
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

end GppSeparationConcrete

#print axioms GppSeparationConcrete.separation_two

namespace GppSlopeConcrete

theorem slope_upper_six :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      ∑ p ∈ GppConcreteSeparation.primeRealSet (N₀ + k),
          GppCentreSeparation.slopeCoeff p ≤
        6 * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  apply GppChebyshevSlopeUpper.slope_upper
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

end GppSlopeConcrete

#print axioms GppSlopeConcrete.slope_upper_six

namespace GppLambdaSumConcrete

open ArithmeticFunction

theorem lambda_sum_two_six :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      2 * Real.sqrt (N₀ + k) * Real.log (N₀ + k) ≤
        (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) ∧
      (∑ d ∈ Finset.Ioc 0 (N₀ + k),
          Λ d * (2 * Real.log d / Real.sqrt d)) ≤
        6 * Real.sqrt (N₀ + k) * Real.log (N₀ + k) := by
  apply GppLambdaChebyshevWindow.lambda_window
  · have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  · have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith

end GppLambdaSumConcrete

#print axioms GppLambdaSumConcrete.lambda_sum_two_six

namespace GppThetaConcrete

theorem theta_half_three_half :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (1 / 2 : ℝ) * (N₀ + k) ≤ Chebyshev.theta (N₀ + k) ∧
      Chebyshev.theta (N₀ + k) ≤ (3 / 2 : ℝ) * (N₀ + k) := by
  obtain ⟨N₀, hN₀⟩ := GppThetaEventual.theta_eventually
    (show (1 / 2 : ℝ) < Real.log 2 by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith)
  refine ⟨N₀, fun k => ⟨hN₀ k, ?_⟩⟩
  have hup := GppChebyshevUpper.theta_le_log_four_mul
    (show (0 : ℝ) ≤ N₀ + k by positivity)
  have hlog : Real.log 4 ≤ 3 / 2 := by
    rw [GppChebyshevUpper.log_four_eq]
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  calc Chebyshev.theta (N₀ + k)
      ≤ Real.log 4 * (N₀ + k) := hup
    _ ≤ (3 / 2 : ℝ) * (N₀ + k) := by
        apply mul_le_mul_of_nonneg_right hlog
        positivity

end GppThetaConcrete

#print axioms GppThetaConcrete.theta_half_three_half

namespace GppPsiConcrete

open Filter Topology ArithmeticFunction

theorem psi_quarter_two :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (1 / 4 : ℝ) * (N₀ + k) ≤ Chebyshev.psi (N₀ + k) ∧
      Chebyshev.psi (N₀ + k) ≤ 2 * (N₀ + k) := by
  obtain ⟨N₁, hN₁⟩ := GppThetaConcrete.theta_half_three_half
  have hev : ∀ᶠ x : ℝ in atTop,
      |((∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
        Chebyshev.theta x) / x| < 1 / 4 :=
    GppPsiThetaDischarge.tendsto_diff_div.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max R 1)
  refine ⟨max N₁ N₂, ?_⟩
  intro k
  set m := max N₁ N₂ + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₁ + k₁ :=
    ⟨m - N₁, by omega⟩
  obtain ⟨hlow, hup⟩ := hN₁ k₁
  rw [← hk₁] at hlow hup
  have hmR : R ≤ m := by
    have h1 : R ≤ N₂ := le_trans (le_max_left _ _)
      hN₂.le
    have h2 : (N₂ : ℝ) ≤ m := by
      exact_mod_cast le_trans (le_max_right _ _)
        (Nat.le_add_right _ _)
    linarith
  have hmpos : (0 : ℝ) < m := by
    have h1 : (1 : ℝ) < N₂ := lt_of_le_of_lt
      (le_max_right _ _) hN₂
    have h2 : (N₂ : ℝ) ≤ m := by
      exact_mod_cast le_trans (le_max_right _ _)
        (Nat.le_add_right _ _)
    linarith
  have hdiff := hR m hmR
  have hpsi : Chebyshev.psi m =
      ∑ d ∈ Finset.Ioc 0 ⌊(m : ℝ)⌋₊, Λ d := rfl
  have hfloor : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  rw [hfloor] at hdiff
  have hbound : |Chebyshev.psi m - Chebyshev.theta m| <
      (1 / 4 : ℝ) * m := by
    have h1 : |(Chebyshev.psi m - Chebyshev.theta m) / m| <
        1 / 4 := by
      simpa [hpsi] using hdiff
    rw [abs_div] at h1
    have h2 : |(m : ℝ)| = m := abs_of_pos hmpos
    rw [h2] at h1
    exact (div_lt_iff₀ hmpos).1 h1
  have hge : -(1 / 4 : ℝ) * m <
      Chebyshev.psi m - Chebyshev.theta m :=
    neg_lt_of_abs_lt hbound
  have hle : Chebyshev.psi m - Chebyshev.theta m <
      (1 / 4 : ℝ) * m := lt_of_abs_lt hbound
  constructor <;> linarith

end GppPsiConcrete

#print axioms GppPsiConcrete.psi_quarter_two

namespace GppPrimeCountConcrete

theorem prime_count_lower :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (N₀ + k : ℝ) / (2 * Real.log (N₀ + k)) ≤
        (Nat.primesLE (N₀ + k)).card := by
  obtain ⟨N₀, hN₀⟩ := GppThetaConcrete.theta_half_three_half
  refine ⟨max N₀ 2, ?_⟩
  intro k
  set m := max N₀ 2 + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₀ + k₁ :=
    ⟨m - N₀, by omega⟩
  obtain ⟨hlow, -⟩ := hN₀ k₁
  rw [← hk₁] at hlow
  have hm2 : 2 ≤ m := by omega
  have hlogpos : 0 < Real.log m := by
    apply Real.log_pos
    exact_mod_cast lt_of_lt_of_le (by norm_num) hm2
  have htheta_le :
      Chebyshev.theta m ≤
        (Nat.primesLE m).card * Real.log m := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    calc ∑ p ∈ Nat.primesLE m, Real.log p
        ≤ ∑ _p ∈ Nat.primesLE m, Real.log m := by
          apply Finset.sum_le_sum
          intro p hp
          apply Real.log_le_log
            (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos)
          exact_mod_cast Nat.le_of_mem_primesLE hp
      _ = (Nat.primesLE m).card * Real.log m := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmain : (m : ℝ) / 2 ≤
      (Nat.primesLE m).card * Real.log m := by
    linarith
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log m)]
  calc (m : ℝ)
      ≤ 2 * ((Nat.primesLE m).card * Real.log m) := by
        linarith
    _ = (Nat.primesLE m).card * (2 * Real.log m) := by ring

end GppPrimeCountConcrete

#print axioms GppPrimeCountConcrete.prime_count_lower

namespace GppPrimeCountUpper

theorem prime_count_upper :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (Nat.primesLE (N₀ + k)).card ≤ 3 * (N₀ + k) := by
  obtain ⟨N₀, hN₀⟩ := GppThetaConcrete.theta_half_three_half
  refine ⟨N₀, ?_⟩
  intro k
  obtain ⟨-, hup⟩ := hN₀ k
  have htheta_ge :
      (Nat.primesLE (N₀ + k)).card * Real.log 2 ≤
        Chebyshev.theta (N₀ + k) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    calc (Nat.primesLE (N₀ + k)).card * Real.log 2
        = ∑ _p ∈ Nat.primesLE (N₀ + k), Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Nat.primesLE (N₀ + k), Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          apply Real.log_le_log (by norm_num)
          exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hcard_nonneg :
      (0 : ℝ) ≤ (Nat.primesLE (N₀ + k)).card := by positivity
  have hm_nonneg : (0 : ℝ) ≤ N₀ + k := by positivity
  have hmain : (Nat.primesLE (N₀ + k)).card ≤
      3 * (N₀ + k) := by nlinarith
  exact_mod_cast hmain

end GppPrimeCountUpper

#print axioms GppPrimeCountUpper.prime_count_upper

namespace GppPrimeCountWindow

theorem prime_count_window :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (N₀ + k : ℝ) / (2 * Real.log (N₀ + k)) ≤
        (Nat.primesLE (N₀ + k)).card ∧
      (Nat.primesLE (N₀ + k)).card ≤ 3 * (N₀ + k) := by
  obtain ⟨N₁, hN₁⟩ := GppPrimeCountConcrete.prime_count_lower
  obtain ⟨N₂, hN₂⟩ := GppPrimeCountUpper.prime_count_upper
  refine ⟨max N₁ N₂, ?_⟩
  intro k
  set m := max N₁ N₂ + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₁ + k₁ :=
    ⟨m - N₁, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, m = N₂ + k₂ :=
    ⟨m - N₂, by omega⟩
  have hlow := hN₁ k₁
  have hup := hN₂ k₂
  rw [← hk₁] at hlow
  rw [← hk₂] at hup
  exact ⟨hlow, hup⟩

end GppPrimeCountWindow

#print axioms GppPrimeCountWindow.prime_count_window

namespace GppBertrandCount

theorem prime_count_two_mul_gt {m : ℕ} (hm : m ≠ 0) :
    (Nat.primesLE m).card < (Nat.primesLE (2 * m)).card := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  apply Finset.card_lt_card
  constructor
  · intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨le_trans hq.1 (by omega), hq.2⟩
  · intro hsub
    have hp_mem : p ∈ Nat.primesLE (2 * m) := by
      rw [Nat.mem_primesLE]
      exact ⟨hp2m, hpprime⟩
    have := hsub hp_mem
    rw [Nat.mem_primesLE] at this
    omega

end GppBertrandCount

#print axioms GppBertrandCount.prime_count_two_mul_gt

namespace GppBertrandTheta

theorem theta_lt_theta_two_mul {m : ℕ} (hm : m ≠ 0) :
    Chebyshev.theta m < Chebyshev.theta (2 * m) := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  rw [Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log]
  apply Finset.sum_lt_sum_of_subset _ _ _ _
  · intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨le_trans hq.1 (by omega), hq.2⟩
  · rw [Nat.mem_primesLE]
    exact ⟨hp2m, hpprime⟩
  · rw [Nat.mem_primesLE]
    omega
  · exact Real.log_pos (by exact_mod_cast hpprime.one_lt)
  · intro q hq _
    exact Real.log_nonneg (by
      exact_mod_cast (Nat.mem_primesLE.1 hq).2.one_lt.le)

end GppBertrandTheta

#print axioms GppBertrandTheta.theta_lt_theta_two_mul

namespace GppBertrandPsi

open ArithmeticFunction

theorem psi_lt_psi_two_mul {m : ℕ} (hm : m ≠ 0) :
    Chebyshev.psi m < Chebyshev.psi (2 * m) := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  have hfloor_m : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  have hfloor_2m : ⌊((2 * m : ℕ) : ℝ)⌋₊ = 2 * m := by
    exact Nat.floor_natCast _
  rw [Chebyshev.psi, Chebyshev.psi, hfloor_m, hfloor_2m]
  apply Finset.sum_lt_sum_of_subset _ _ _ _
  · intro q hq
    rw [Finset.mem_Ioc] at hq ⊢
    omega
  · rw [Finset.mem_Ioc]
    omega
  · rw [Finset.mem_Ioc]
    omega
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hpprime]
    exact Real.log_pos (by exact_mod_cast hpprime.one_lt)
  · intro q _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

end GppBertrandPsi

#print axioms GppBertrandPsi.psi_lt_psi_two_mul

namespace GppBertrandSlope

theorem slope_lt_slope_two_mul {m : ℕ} (hm : m ≠ 0) :
    (∑ p ∈ Nat.primesLE m,
      2 * Real.log p / Real.sqrt p) <
    ∑ p ∈ Nat.primesLE (2 * m),
      2 * Real.log p / Real.sqrt p := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  apply Finset.sum_lt_sum_of_subset _ _ _ _
  · intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨le_trans hq.1 (by omega), hq.2⟩
  · rw [Nat.mem_primesLE]
    exact ⟨hp2m, hpprime⟩
  · rw [Nat.mem_primesLE]
    omega
  · exact GppPrimeCoefficients.primeCoeff_pos
      (by exact_mod_cast hpprime.one_lt)
  · intro q hq _
    exact (GppPrimeCoefficients.primeCoeff_pos
      (by exact_mod_cast (Nat.mem_primesLE.1 hq).2.one_lt)).le

end GppBertrandSlope

#print axioms GppBertrandSlope.slope_lt_slope_two_mul

namespace GppBertrandLambda

open ArithmeticFunction

theorem lambda_sum_lt_two_mul {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ Finset.Ioc 0 m,
      Λ d * (2 * Real.log d / Real.sqrt d)) <
    ∑ d ∈ Finset.Ioc 0 (2 * m),
      Λ d * (2 * Real.log d / Real.sqrt d) := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  apply Finset.sum_lt_sum_of_subset _ _ _ _
  · intro q hq
    rw [Finset.mem_Ioc] at hq ⊢
    omega
  · rw [Finset.mem_Ioc]
    omega
  · rw [Finset.mem_Ioc]
    omega
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hpprime]
    have hlog : 0 < Real.log p :=
      Real.log_pos (by exact_mod_cast hpprime.one_lt)
    have hsqrt : 0 < Real.sqrt p :=
      Real.sqrt_pos.2 (by exact_mod_cast hpprime.pos)
    positivity
  · intro q hq _
    rw [Finset.mem_Ioc] at hq
    have hlog : 0 ≤ Real.log q :=
      Real.log_nonneg (by exact_mod_cast hq.1)
    have hsqrt : 0 < Real.sqrt q :=
      Real.sqrt_pos.2 (by exact_mod_cast hq.1)
    have hΛ : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
    positivity

end GppBertrandLambda

#print axioms GppBertrandLambda.lambda_sum_lt_two_mul

namespace GppThetaRatioConcrete

theorem theta_ratio_half_three_half :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (1 / 2 : ℝ) ≤
        Chebyshev.theta (N₀ + k) / (N₀ + k) ∧
      Chebyshev.theta (N₀ + k) / (N₀ + k) ≤ 3 / 2 := by
  obtain ⟨N₀, hN₀⟩ := GppThetaConcrete.theta_half_three_half
  refine ⟨max N₀ 1, ?_⟩
  intro k
  set m := max N₀ 1 + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₀ + k₁ :=
    ⟨m - N₀, by omega⟩
  obtain ⟨hlow, hup⟩ := hN₀ k₁
  rw [← hk₁] at hlow hup
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  constructor
  · rw [le_div_iff₀ hmpos]
    linarith
  · rw [div_le_iff₀ hmpos]
    linarith

end GppThetaRatioConcrete

#print axioms GppThetaRatioConcrete.theta_ratio_half_three_half

namespace GppPsiRatioConcrete

theorem psi_ratio_quarter_two :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (1 / 4 : ℝ) ≤
        Chebyshev.psi (N₀ + k) / (N₀ + k) ∧
      Chebyshev.psi (N₀ + k) / (N₀ + k) ≤ 2 := by
  obtain ⟨N₀, hN₀⟩ := GppPsiConcrete.psi_quarter_two
  refine ⟨max N₀ 1, ?_⟩
  intro k
  set m := max N₀ 1 + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₀ + k₁ :=
    ⟨m - N₀, by omega⟩
  obtain ⟨hlow, hup⟩ := hN₀ k₁
  rw [← hk₁] at hlow hup
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  constructor
  · rw [le_div_iff₀ hmpos]
    linarith
  · rw [div_le_iff₀ hmpos]
    linarith

end GppPsiRatioConcrete

#print axioms GppPsiRatioConcrete.psi_ratio_quarter_two

namespace GppPrimeCountRatioConcrete

theorem prime_count_ratio :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      1 / (2 * Real.log (N₀ + k)) ≤
        (Nat.primesLE (N₀ + k)).card / (N₀ + k) ∧
      (Nat.primesLE (N₀ + k)).card / (N₀ + k) ≤ 3 := by
  obtain ⟨N₀, hN₀⟩ := GppPrimeCountWindow.prime_count_window
  refine ⟨max N₀ 2, ?_⟩
  intro k
  set m := max N₀ 2 + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₀ + k₁ :=
    ⟨m - N₀, by omega⟩
  obtain ⟨hlow, hup⟩ := hN₀ k₁
  rw [← hk₁] at hlow hup
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hlog : 0 < Real.log m := by
    apply Real.log_pos
    have : 1 < m := by omega
    exact_mod_cast this
  constructor
  · rw [div_le_div_iff (by positivity :
        (0 : ℝ) < 2 * Real.log m) hmpos]
    calc 1 * m = m := one_mul m
      _ ≤ (Nat.primesLE m).card * (2 * Real.log m) := by
          rw [div_le_iff₀ (by positivity :
            (0 : ℝ) < 2 * Real.log m)] at hlow
          linarith
  · rw [div_le_iff₀ hmpos]
    linarith

end GppPrimeCountRatioConcrete

#print axioms GppPrimeCountRatioConcrete.prime_count_ratio

namespace GppConcreteRatioWindow

theorem concrete_ratio_window :
    ∃ N₀ : ℕ, ∀ k : ℕ,
      (1 / 2 : ℝ) ≤ Chebyshev.theta (N₀ + k) / (N₀ + k) ∧
      Chebyshev.theta (N₀ + k) / (N₀ + k) ≤ 3 / 2 ∧
      (1 / 4 : ℝ) ≤ Chebyshev.psi (N₀ + k) / (N₀ + k) ∧
      Chebyshev.psi (N₀ + k) / (N₀ + k) ≤ 2 ∧
      1 / (2 * Real.log (N₀ + k)) ≤
        (Nat.primesLE (N₀ + k)).card / (N₀ + k) ∧
      (Nat.primesLE (N₀ + k)).card / (N₀ + k) ≤ 3 := by
  obtain ⟨N₁, hN₁⟩ :=
    GppThetaRatioConcrete.theta_ratio_half_three_half
  obtain ⟨N₂, hN₂⟩ := GppPsiRatioConcrete.psi_ratio_quarter_two
  obtain ⟨N₃, hN₃⟩ := GppPrimeCountRatioConcrete.prime_count_ratio
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro k
  set m := max (max N₁ N₂) N₃ + k with hmdef
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, m = N₁ + k₁ :=
    ⟨m - N₁, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, m = N₂ + k₂ :=
    ⟨m - N₂, by omega⟩
  obtain ⟨k₃, hk₃⟩ : ∃ k₃ : ℕ, m = N₃ + k₃ :=
    ⟨m - N₃, by omega⟩
  obtain ⟨h1, h2⟩ := hN₁ k₁
  obtain ⟨h3, h4⟩ := hN₂ k₂
  obtain ⟨h5, h6⟩ := hN₃ k₃
  rw [← hk₁] at h1 h2
  rw [← hk₂] at h3 h4
  rw [← hk₃] at h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end GppConcreteRatioWindow

#print axioms GppConcreteRatioWindow.concrete_ratio_window

namespace GppBertrandWindow

open ArithmeticFunction

theorem bertrand_window {m : ℕ} (hm : m ≠ 0) :
    (Nat.primesLE m).card < (Nat.primesLE (2 * m)).card ∧
    Chebyshev.theta m < Chebyshev.theta (2 * m) ∧
    Chebyshev.psi m < Chebyshev.psi (2 * m) ∧
    (∑ p ∈ Nat.primesLE m,
      2 * Real.log p / Real.sqrt p) <
    (∑ p ∈ Nat.primesLE (2 * m),
      2 * Real.log p / Real.sqrt p) ∧
    (∑ d ∈ Finset.Ioc 0 m,
      Λ d * (2 * Real.log d / Real.sqrt d)) <
    ∑ d ∈ Finset.Ioc 0 (2 * m),
      Λ d * (2 * Real.log d / Real.sqrt d) :=
  ⟨GppBertrandCount.prime_count_two_mul_gt hm,
   GppBertrandTheta.theta_lt_theta_two_mul hm,
   GppBertrandPsi.psi_lt_psi_two_mul hm,
   GppBertrandSlope.slope_lt_slope_two_mul hm,
   GppBertrandLambda.lambda_sum_lt_two_mul hm⟩

end GppBertrandWindow

#print axioms GppBertrandWindow.bertrand_window

namespace GppBertrandQuadruple

open ArithmeticFunction

theorem bertrand_quadruple {m : ℕ} (hm : m ≠ 0) :
    (Nat.primesLE m).card < (Nat.primesLE (4 * m)).card ∧
    Chebyshev.theta m < Chebyshev.theta (4 * m) ∧
    Chebyshev.psi m < Chebyshev.psi (4 * m) ∧
    (∑ p ∈ Nat.primesLE m,
      2 * Real.log p / Real.sqrt p) <
    (∑ p ∈ Nat.primesLE (4 * m),
      2 * Real.log p / Real.sqrt p) ∧
    (∑ d ∈ Finset.Ioc 0 m,
      Λ d * (2 * Real.log d / Real.sqrt d)) <
    ∑ d ∈ Finset.Ioc 0 (4 * m),
      Λ d * (2 * Real.log d / Real.sqrt d) := by
  have h1 := GppBertrandWindow.bertrand_window hm
  have h2 := GppBertrandWindow.bertrand_window
    (m := 2 * m) (by omega)
  have h4 : 2 * (2 * m) = 4 * m := by ring
  rw [h4] at h2
  exact ⟨lt_trans h1.1 h2.1, lt_trans h1.2.1 h2.2.1,
    lt_trans h1.2.2.1 h2.2.2.1,
    lt_trans h1.2.2.2.1 h2.2.2.2.1,
    lt_trans h1.2.2.2.2 h2.2.2.2.2⟩

end GppBertrandQuadruple

#print axioms GppBertrandQuadruple.bertrand_quadruple

namespace GppBertrandPower

open ArithmeticFunction

theorem bertrand_power {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    (Nat.primesLE m).card <
      (Nat.primesLE (2 ^ (k + 1) * m)).card ∧
    Chebyshev.theta m < Chebyshev.theta (2 ^ (k + 1) * m) ∧
    Chebyshev.psi m < Chebyshev.psi (2 ^ (k + 1) * m) ∧
    (∑ p ∈ Nat.primesLE m,
      2 * Real.log p / Real.sqrt p) <
    (∑ p ∈ Nat.primesLE (2 ^ (k + 1) * m),
      2 * Real.log p / Real.sqrt p) ∧
    (∑ d ∈ Finset.Ioc 0 m,
      Λ d * (2 * Real.log d / Real.sqrt d)) <
    ∑ d ∈ Finset.Ioc 0 (2 ^ (k + 1) * m),
      Λ d * (2 * Real.log d / Real.sqrt d) := by
  induction k with
  | zero =>
      simpa using GppBertrandWindow.bertrand_window hm
  | succ k ih =>
      have hstep := GppBertrandWindow.bertrand_window
        (m := 2 ^ (k + 1) * m) (by simp [hm])
      have hpow : 2 * (2 ^ (k + 1) * m) =
          2 ^ (k + 1 + 1) * m := by
        rw [pow_succ]
        ring
      rw [hpow] at hstep
      exact ⟨lt_trans ih.1 hstep.1,
        lt_trans ih.2.1 hstep.2.1,
        lt_trans ih.2.2.1 hstep.2.2.1,
        lt_trans ih.2.2.2.1 hstep.2.2.2.1,
        lt_trans ih.2.2.2.2 hstep.2.2.2.2⟩

end GppBertrandPower

#print axioms GppBertrandPower.bertrand_power

namespace GppThetaTendsto

open Filter Topology

theorem theta_tendsto_atTop :
    Tendsto (fun m : ℕ => Chebyshev.theta m)
      atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := GppThetaConcrete.theta_half_three_half
  apply tendsto_atTop_mono' atTop _ _
  · filter_upwards [eventually_ge_atTop N₀] with m hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
      ⟨m - N₀, by omega⟩
    obtain ⟨hlow, -⟩ := hN₀ k
    rw [← hk] at hlow
    exact hlow
  · exact tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0 : ℝ) < 2)

end GppThetaTendsto

#print axioms GppThetaTendsto.theta_tendsto_atTop

namespace GppPsiTendsto

open Filter Topology

theorem psi_tendsto_atTop :
    Tendsto (fun m : ℕ => Chebyshev.psi m)
      atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := GppPsiConcrete.psi_quarter_two
  apply tendsto_atTop_mono' atTop _ _
  · filter_upwards [eventually_ge_atTop N₀] with m hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
      ⟨m - N₀, by omega⟩
    obtain ⟨hlow, -⟩ := hN₀ k
    rw [← hk] at hlow
    exact hlow
  · exact tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0 : ℝ) < 4)

end GppPsiTendsto

#print axioms GppPsiTendsto.psi_tendsto_atTop

namespace GppPrimeCountTendsto

open Filter Topology

theorem prime_count_pow_ge (k : ℕ) :
    k ≤ (Nat.primesLE (2 ^ k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := GppBertrandCount.prime_count_two_mul_gt
        (m := 2 ^ k) (by positivity)
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
        rw [pow_succ]
        ring
      rw [hpow] at hstep
      omega

theorem prime_count_tendsto_atTop :
    Tendsto (fun m : ℕ => (Nat.primesLE m).card)
      atTop atTop := by
  rw [tendsto_atTop]
  intro B
  filter_upwards [eventually_ge_atTop (2 ^ B)] with m hm
  exact le_trans (prime_count_pow_ge B)
    (Finset.card_le_card (Nat.primesLE_mono hm))

end GppPrimeCountTendsto

#print axioms GppPrimeCountTendsto.prime_count_tendsto_atTop

namespace GppLambdaTendsto

open Filter Topology ArithmeticFunction

theorem lambda_sum_tendsto_atTop :
    Tendsto (fun m : ℕ =>
      ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d))
      atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := GppLambdaSumConcrete.lambda_sum_two_six
  apply tendsto_atTop_mono' atTop _ _
  · filter_upwards [eventually_ge_atTop N₀] with m hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
      ⟨m - N₀, by omega⟩
    obtain ⟨hlow, -⟩ := hN₀ k
    rw [← hk] at hlow
    exact hlow
  · have hsqrt : Tendsto
        (fun m : ℕ => Real.sqrt m) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop
    have hlog : Tendsto
        (fun m : ℕ => Real.log m) atTop atTop :=
      Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop
    simpa [mul_comm] using
      (hsqrt.atTop_mul_atTop hlog).atTop_mul_const
        (by norm_num : (0 : ℝ) < 2)

end GppLambdaTendsto

#print axioms GppLambdaTendsto.lambda_sum_tendsto_atTop

namespace GppSlopeTendsto

open Filter Topology ArithmeticFunction

theorem slope_tendsto_atTop :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p)
      atTop atTop := by
  obtain ⟨K, hK⟩ := GppLambdaSandwich.exists_sandwich
  obtain ⟨N₀, hN₀⟩ := GppLambdaSumConcrete.lambda_sum_two_six
  have hexcess := GppLambdaRatioDischarge.excess_ratio_tendsto_zero
  have hsmall : ∀ᶠ m : ℕ in atTop,
      |K| * ((Real.log m) ^ 2 /
        (Real.sqrt m * Real.log m)) ≤ 1 := by
    have h := (tendsto_const_nhds.mul hexcess)
    have hlim : Tendsto
        (fun m : ℕ => |K| * ((Real.log m) ^ 2 /
          (Real.sqrt m * Real.log m)))
        atTop (𝓝 0) := by simpa using h
    exact hlim.eventually (eventually_le_nhds one_pos)
  apply tendsto_atTop_mono' atTop _ _
  · filter_upwards [eventually_ge_atTop (max N₀ 3), hsmall]
      with m hm hsm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
      ⟨m - N₀, by omega⟩
    obtain ⟨hlow, -⟩ := hN₀ k
    rw [← hk] at hlow
    obtain ⟨-, hup⟩ := hK m (by omega)
    have hpos : 0 < Real.sqrt m * Real.log m := by
      apply mul_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m)))
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < m)
    have hKle : K * (Real.log m) ^ 2 ≤
        Real.sqrt m * Real.log m := by
      have h1 : K * (Real.log m) ^ 2 ≤
          |K| * (Real.log m) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
      have h2 : |K| * (Real.log m) ^ 2 ≤
          Real.sqrt m * Real.log m := by
        have := mul_le_mul_of_nonneg_right hsm hpos.le
        rwa [one_mul, mul_div_cancel₀ _ hpos.ne'] at this
      exact le_trans h1 h2
    linarith
  · have hsqrt : Tendsto
        (fun m : ℕ => Real.sqrt m) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop
    have hlog : Tendsto
        (fun m : ℕ => Real.log m) atTop atTop :=
      Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop
    exact hsqrt.atTop_mul_atTop hlog

end GppSlopeTendsto

#print axioms GppSlopeTendsto.slope_tendsto_atTop

namespace GppTendstoWindow

open Filter Topology ArithmeticFunction

theorem tendsto_window :
    Tendsto (fun m : ℕ => (Nat.primesLE m).card)
        atTop atTop ∧
    Tendsto (fun m : ℕ => Chebyshev.theta m)
        atTop atTop ∧
    Tendsto (fun m : ℕ => Chebyshev.psi m)
        atTop atTop ∧
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p)
        atTop atTop ∧
    Tendsto (fun m : ℕ =>
      ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d))
        atTop atTop :=
  ⟨GppPrimeCountTendsto.prime_count_tendsto_atTop,
   GppThetaTendsto.theta_tendsto_atTop,
   GppPsiTendsto.psi_tendsto_atTop,
   GppSlopeTendsto.slope_tendsto_atTop,
   GppLambdaTendsto.lambda_sum_tendsto_atTop⟩

end GppTendstoWindow

#print axioms GppTendstoWindow.tendsto_window

namespace GppPsiThetaRatio

open Filter Topology ArithmeticFunction

theorem psi_div_theta_tendsto_one :
    Tendsto (fun m : ℕ =>
      Chebyshev.psi m / Chebyshev.theta m)
      atTop (𝓝 1) := by
  have hdiff : Tendsto
      (fun m : ℕ =>
        (Chebyshev.psi m - Chebyshev.theta m) /
          Chebyshev.theta m)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ _
    · obtain ⟨N₀, hN₀⟩ := GppThetaConcrete.theta_half_three_half
      filter_upwards [eventually_ge_atTop (max N₀ 2)]
          with m hm
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
        ⟨m - N₀, by omega⟩
      obtain ⟨hlow, -⟩ := hN₀ k
      rw [← hk] at hlow
      have hmpos : (0 : ℝ) < m := by
        exact_mod_cast (by omega : 0 < m)
      have htheta : 0 < Chebyshev.theta m := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos htheta]
      rw [div_le_iff₀ htheta]
      calc |Chebyshev.psi m - Chebyshev.theta m|
          ≤ 2 * |(Chebyshev.psi m - Chebyshev.theta m) / m| *
              Chebyshev.theta m := by
            rw [abs_div, abs_of_pos hmpos, div_mul_eq_mul_div,
              le_div_iff₀ hmpos]
            nlinarith [hlow, abs_nonneg
              (Chebyshev.psi m - Chebyshev.theta m)]
    · have h := GppPsiThetaDischarge.tendsto_diff_div.comp
        tendsto_natCast_atTop_atTop
      simp only [Nat.floor_natCast] at h
      simpa [Chebyshev.psi] using
        (h.abs.const_mul 2)
  have heq : (fun m : ℕ =>
        Chebyshev.psi m / Chebyshev.theta m) =ᶠ[atTop]
      fun m : ℕ => 1 +
        (Chebyshev.psi m - Chebyshev.theta m) /
          Chebyshev.theta m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have htheta : Chebyshev.theta m ≠ 0 := by
      have h := GppBertrandTheta.theta_lt_theta_two_mul
        (m := 1) (by norm_num)
      have hmono : Chebyshev.theta 2 ≤ Chebyshev.theta m := by
        rw [Chebyshev.theta_eq_sum_primesLE_log,
          Chebyshev.theta_eq_sum_primesLE_log]
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Nat.primesLE_mono hm)
        intro p _ _
        exact Real.log_nonneg (by positivity)
      simp at h
      exact ne_of_gt (lt_of_lt_of_le h hmono)
    field_simp
    ring
  exact (tendsto_const_nhds.add hdiff).congr' heq.symm

end GppPsiThetaRatio

#print axioms GppPsiThetaRatio.psi_div_theta_tendsto_one

namespace GppThetaPsiRatio

open Filter Topology

theorem theta_div_psi_tendsto_one :
    Tendsto (fun m : ℕ =>
      Chebyshev.theta m / Chebyshev.psi m)
      atTop (𝓝 1) := by
  have h := GppPsiThetaRatio.psi_div_theta_tendsto_one.inv₀
    (by norm_num : (1 : ℝ) ≠ 0)
  simpa [div_eq_mul_inv, mul_comm] using h

end GppThetaPsiRatio

#print axioms GppThetaPsiRatio.theta_div_psi_tendsto_one

namespace GppLambdaSlopeRatio

open Filter Topology ArithmeticFunction

theorem lambda_div_slope_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d)) /
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p)
      atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := GppLambdaSandwich.exists_sandwich
  obtain ⟨N₀, hN₀⟩ := GppLambdaSumConcrete.lambda_sum_two_six
  have hdiff : Tendsto (fun m : ℕ =>
      ((∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d)) -
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p) /
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ _
    · have hexcess :=
        GppLambdaRatioDischarge.excess_ratio_tendsto_zero
      have hsmall : ∀ᶠ m : ℕ in atTop,
          |K| * ((Real.log m) ^ 2 /
            (Real.sqrt m * Real.log m)) ≤ 1 := by
        have hlim : Tendsto
            (fun m : ℕ => |K| * ((Real.log m) ^ 2 /
              (Real.sqrt m * Real.log m)))
            atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hexcess
        exact hlim.eventually (eventually_le_nhds one_pos)
      filter_upwards [eventually_ge_atTop (max N₀ 3), hsmall]
          with m hm hsm
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m = N₀ + k :=
        ⟨m - N₀, by omega⟩
      obtain ⟨hlow, -⟩ := hN₀ k
      rw [← hk] at hlow
      obtain ⟨hslopele, hup⟩ := hK m (by omega)
      have hpos : 0 < Real.sqrt m * Real.log m := by
        apply mul_pos
          (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m)))
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < m)
      have hKle : K * (Real.log m) ^ 2 ≤
          Real.sqrt m * Real.log m := by
        have h1 : K * (Real.log m) ^ 2 ≤
            |K| * (Real.log m) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
        have h2 : |K| * (Real.log m) ^ 2 ≤
            Real.sqrt m * Real.log m := by
          have := mul_le_mul_of_nonneg_right hsm hpos.le
          rwa [one_mul, mul_div_cancel₀ _ hpos.ne'] at this
        exact le_trans h1 h2
      have hslopelower : Real.sqrt m * Real.log m ≤
          ∑ p ∈ Nat.primesLE m,
            GppCentreSeparation.slopeCoeff p := by linarith
      have hslopepos : 0 <
          ∑ p ∈ Nat.primesLE m,
            GppCentreSeparation.slopeCoeff p :=
        lt_of_lt_of_le hpos hslopelower
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hslopepos,
        div_le_iff₀ hslopepos]
      have hdiffnonneg : 0 ≤
          (∑ d ∈ Finset.Ioc 0 m,
            Λ d * (2 * Real.log d / Real.sqrt d)) -
          ∑ p ∈ Nat.primesLE m,
            GppCentreSeparation.slopeCoeff p := by linarith
      rw [abs_of_nonneg hdiffnonneg]
      calc (∑ d ∈ Finset.Ioc 0 m,
              Λ d * (2 * Real.log d / Real.sqrt d)) -
            ∑ p ∈ Nat.primesLE m,
              GppCentreSeparation.slopeCoeff p
          ≤ |K| * (Real.log m) ^ 2 := by
            have h1 : K * (Real.log m) ^ 2 ≤
                |K| * (Real.log m) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self K)
                (sq_nonneg _)
            linarith
        _ = (|K| * ((Real.log m) ^ 2 /
              (Real.sqrt m * Real.log m))) *
              (Real.sqrt m * Real.log m) := by
            field_simp
            ring
        _ ≤ (|K| * ((Real.log m) ^ 2 /
              (Real.sqrt m * Real.log m))) *
              ∑ p ∈ Nat.primesLE m,
                GppCentreSeparation.slopeCoeff p :=
            mul_le_mul_of_nonneg_left hslopelower
              (by positivity)
    · simpa using tendsto_const_nhds.mul
        GppLambdaRatioDischarge.excess_ratio_tendsto_zero
  have heq : (fun m : ℕ =>
        (∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) /
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) =ᶠ[atTop]
      fun m : ℕ => 1 +
        ((∑ d ∈ Finset.Ioc 0 m,
          Λ d * (2 * Real.log d / Real.sqrt d)) -
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p) /
        ∑ p ∈ Nat.primesLE m,
          GppCentreSeparation.slopeCoeff p := by
    filter_upwards [GppSlopeTendsto.slope_tendsto_atTop.eventually
      (eventually_gt_atTop 0)] with m hm
    field_simp
    ring
  exact (tendsto_const_nhds.add hdiff).congr' heq.symm

end GppLambdaSlopeRatio

#print axioms GppLambdaSlopeRatio.lambda_div_slope_tendsto_one

namespace GppSlopeLambdaRatio

open Filter Topology ArithmeticFunction

theorem slope_div_lambda_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p) /
      ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d))
      atTop (𝓝 1) := by
  have h := GppLambdaSlopeRatio.lambda_div_slope_tendsto_one.inv₀
    (by norm_num : (1 : ℝ) ≠ 0)
  simpa [div_eq_mul_inv, mul_comm] using h

end GppSlopeLambdaRatio

#print axioms GppSlopeLambdaRatio.slope_div_lambda_tendsto_one

namespace GppRatioTendstoWindow

open Filter Topology ArithmeticFunction

theorem ratio_tendsto_window :
    Tendsto (fun m : ℕ =>
      Chebyshev.psi m / Chebyshev.theta m)
        atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      Chebyshev.theta m / Chebyshev.psi m)
        atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d)) /
      ∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p)
        atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p) /
      ∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d))
        atTop (𝓝 1) :=
  ⟨GppPsiThetaRatio.psi_div_theta_tendsto_one,
   GppThetaPsiRatio.theta_div_psi_tendsto_one,
   GppLambdaSlopeRatio.lambda_div_slope_tendsto_one,
   GppSlopeLambdaRatio.slope_div_lambda_tendsto_one⟩

end GppRatioTendstoWindow

#print axioms GppRatioTendstoWindow.ratio_tendsto_window

namespace GppPNTThetaPsiIff

open Filter Topology ArithmeticFunction

theorem pntTheta_iff_pntPsi :
    GppPNTInput.PNTTheta ↔ GppPNTPsiRoute.PNTPsi := by
  constructor
  · intro htheta
    have hdiff := GppPsiThetaDischarge.tendsto_diff_div
    have hsum := htheta.add hdiff
    have heq : (fun x : ℝ =>
          (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) / x) =ᶠ[atTop]
        fun x : ℝ => Chebyshev.theta x / x +
          ((∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d) -
            Chebyshev.theta x) / x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
      ring
    exact (by simpa using hsum).congr' heq.symm
  · intro hpsi
    exact GppPNTPsiTheta.pntTheta_of_pntPsi hpsi

end GppPNTThetaPsiIff

#print axioms GppPNTThetaPsiIff.pntTheta_iff_pntPsi

namespace GppSlopeLambdaRatioFourIff

open Filter Topology ArithmeticFunction

theorem slope_ratio_four_iff_lambda_ratio_four :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m,
        GppCentreSeparation.slopeCoeff p) /
        (Real.sqrt m * Real.log m))
        atTop (𝓝 4) ↔
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m,
        Λ d * (2 * Real.log d / Real.sqrt d)) /
        (Real.sqrt m * Real.log m))
        atTop (𝓝 4) := by
  constructor
  · intro hslope
    have hprod :=
      GppLambdaSlopeRatio.lambda_div_slope_tendsto_one.mul hslope
    have heq : (fun m : ℕ =>
          (∑ d ∈ Finset.Ioc 0 m,
            Λ d * (2 * Real.log d / Real.sqrt d)) /
            (Real.sqrt m * Real.log m)) =ᶠ[atTop]
        fun m : ℕ =>
          ((∑ d ∈ Finset.Ioc 0 m,
            Λ d * (2 * Real.log d / Real.sqrt d)) /
            ∑ p ∈ Nat.primesLE m,
              GppCentreSeparation.slopeCoeff p) *
          ((∑ p ∈ Nat.primesLE m,
              GppCentreSeparation.slopeCoeff p) /
            (Real.sqrt m * Real.log m)) := by
      filter_upwards
        [GppSlopeTendsto.slope_tendsto_atTop.eventually
          (eventually_gt_atTop 0),
         eventually_ge_atTop 2] with m hm hm2
      have hsqrtlog : Real.sqrt m * Real.log m ≠ 0 := by
        apply mul_ne_zero
        · exact Real.sqrt_ne_zero'.2
            (by exact_mod_cast (by omega : 0 < m))
        · exact ne_of_gt (Real.log_pos
            (by exact_mod_cast (by omega : 1 < m)))
      field_simp
    exact (by simpa using hprod).congr' heq.symm
  · intro hlambda
    have hprod :=
      GppSlopeLambdaRatio.slope_div_lambda_tendsto_one.mul hlambda
    have heq : (fun m : ℕ =>
          (∑ p ∈ Nat.primesLE m,
            GppCentreSeparation.slopeCoeff p) /
            (Real.sqrt m * Real.log m)) =ᶠ[atTop]
        fun m : ℕ =>
          ((∑ p ∈ Nat.primesLE m,
              GppCentreSeparation.slopeCoeff p) /
            ∑ d ∈ Finset.Ioc 0 m,
              Λ d * (2 * Real.log d / Real.sqrt d)) *
          ((∑ d ∈ Finset.Ioc 0 m,
              Λ d * (2 * Real.log d / Real.sqrt d)) /
            (Real.sqrt m * Real.log m)) := by
      filter_upwards
        [GppLambdaTendsto.lambda_sum_tendsto_atTop.eventually
          (eventually_gt_atTop 0),
         eventually_ge_atTop 2] with m hm hm2
      have hsqrtlog : Real.sqrt m * Real.log m ≠ 0 := by
        apply mul_ne_zero
        · exact Real.sqrt_ne_zero'.2
            (by exact_mod_cast (by omega : 0 < m))
        · exact ne_of_gt (Real.log_pos
            (by exact_mod_cast (by omega : 1 < m)))
      field_simp
    exact (by simpa using hprod).congr' heq.symm

end GppSlopeLambdaRatioFourIff

#print axioms
  GppSlopeLambdaRatioFourIff.slope_ratio_four_iff_lambda_ratio_four

namespace GppMertensRatio

open Filter Topology ArithmeticFunction

theorem mertens_div_log_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m, Λ d / d) / Real.log m)
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m)
      atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => (Real.log m)⁻¹)
      atTop (𝓝 0) := hlog.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ _ _
  · have h : Tendsto
        (fun m : ℕ => 1 - (Real.log m)⁻¹)
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa using h
  · have h : Tendsto
        (fun m : ℕ => 1 + (Real.log 4 + 4) * (Real.log m)⁻¹)
        atTop (𝓝 (1 + (Real.log 4 + 4) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    simpa using h
  · filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨hlow, -⟩ := GppMertens.mertens_first m (by omega)
    have hlogpos : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [le_div_iff₀ hlogpos]
    have : (1 - (Real.log m)⁻¹) * Real.log m =
        Real.log m - 1 := by field_simp; ring
    rw [this]
    exact hlow
  · filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨-, hup⟩ := GppMertens.mertens_first m (by omega)
    have hlogpos : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [div_le_iff₀ hlogpos]
    have : (1 + (Real.log 4 + 4) * (Real.log m)⁻¹) *
        Real.log m = Real.log m + (Real.log 4 + 4) := by
      field_simp; ring
    rw [this]
    exact hup

end GppMertensRatio

#print axioms GppMertensRatio.mertens_div_log_tendsto_one

namespace GppMertensTendsto

open Filter Topology ArithmeticFunction

theorem mertens_tendsto_atTop :
    Tendsto (fun m : ℕ =>
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop _ _
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (GppMertens.mertens_first m hm).1
  · have hlog : Tendsto (fun m : ℕ => Real.log m)
        atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hlog.atTop_add_const (-1)

end GppMertensTendsto

#print axioms GppMertensTendsto.mertens_tendsto_atTop

namespace GppMertensDifferenceBound

open Filter Topology ArithmeticFunction

theorem mertens_sub_log_bound :
    ∀ᶠ m : ℕ in atTop,
      |(∑ d ∈ Finset.Ioc 0 m, Λ d / d) - Real.log m| ≤
        Real.log 4 + 4 := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨hlow, hup⟩ := GppMertens.mertens_first m hm
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

end GppMertensDifferenceBound

#print axioms GppMertensDifferenceBound.mertens_sub_log_bound

namespace GppMertensWindow

open Filter Topology ArithmeticFunction

theorem mertens_window :
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m, Λ d / d) / Real.log m)
        atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d)
        atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      |(∑ d ∈ Finset.Ioc 0 m, Λ d / d) - Real.log m| ≤
        Real.log 4 + 4 :=
  ⟨GppMertensRatio.mertens_div_log_tendsto_one,
   GppMertensTendsto.mertens_tendsto_atTop,
   GppMertensDifferenceBound.mertens_sub_log_bound⟩

end GppMertensWindow

#print axioms GppMertensWindow.mertens_window

namespace GppPrimeMertensRatioUpper

open Filter Topology

theorem prime_mertens_ratio_le_two :
    ∀ᶠ m : ℕ in atTop,
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        Real.log m ≤ 2 := by
  have hlog : Tendsto (fun m : ℕ => Real.log m)
      atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards
    [hlog.eventually (eventually_ge_atTop (Real.log 4 + 4)),
     eventually_ge_atTop 2] with m hm hm2
  have hup := GppMertensExcess.sum_log_prime_div_le
    (m := m) (by omega)
  have hlogpos : 0 < Real.log m :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [div_le_iff₀ hlogpos]
  linarith

end GppPrimeMertensRatioUpper

#print axioms GppPrimeMertensRatioUpper.prime_mertens_ratio_le_two

namespace GppPrimeMertensRatioWindow

open Filter Topology

theorem prime_mertens_ratio_window :
    ∀ᶠ m : ℕ in atTop,
      0 ≤ (∑ p ∈ Nat.primesLE m, Real.log p / p) /
          Real.log m ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
          Real.log m ≤ 2 := by
  filter_upwards
    [GppPrimeMertensRatioUpper.prime_mertens_ratio_le_two,
     eventually_ge_atTop 2] with m hm hm2
  refine ⟨?_, hm⟩
  apply div_nonneg _ (Real.log_nonneg
    (by exact_mod_cast (by omega : 1 ≤ m)))
  apply Finset.sum_nonneg
  intro p hp
  simp only [Nat.mem_primesLE] at hp
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  positivity

end GppPrimeMertensRatioWindow

#print axioms GppPrimeMertensRatioWindow.prime_mertens_ratio_window

namespace GppMertensPairReindex

open ArithmeticFunction

theorem sum_eq_pair_sum {m : ℕ} :
    ∑ d ∈ Finset.Ioc 0 m, Λ d / d =
      ∑ k ∈ Finset.Icc 1
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k := by
  have hfilter :
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d =
        ∑ d ∈ (Finset.Ioc 0 m).filter IsPrimePow,
          Λ d / d := by
    rw [Finset.sum_filter_of_ne]
    intro d _ hne
    by_contra h
    exact hne (by
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff] at h
      simp [h])
  rw [hfilter]
  rw [Chebyshev.sum_PrimePow_eq_sum_sum
    (fun d => Λ d / d) (Nat.cast_nonneg m)]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro p hp
  have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
  have hkpos : 0 < k := (Finset.mem_Icc.1 hk).1
  rw [ArithmeticFunction.vonMangoldt_apply_pow hpprime hkpos]
  simp

end GppMertensPairReindex

#print axioms GppMertensPairReindex.sum_eq_pair_sum

namespace GppMertensPairSplit

open ArithmeticFunction

theorem sum_eq_prime_add_excess {m : ℕ} (hm : 2 ≤ m) :
    ∑ d ∈ Finset.Ioc 0 m, Λ d / d =
      (∑ p ∈ Nat.primesLE m, Real.log p / p) +
      ∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k := by
  rw [GppMertensPairReindex.sum_eq_pair_sum]
  have hN : 1 ≤ ⌊Real.log m / Real.log 2⌋₊ := by
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log 2 ≤ Real.log m := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hm
    simpa using this
  rw [← Finset.sum_Icc_succ_top hN]
  congr 1
  · apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc,
        Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨h0, hm'⟩, hp⟩
        refine ⟨?_, hp⟩
        have hfloor : (p : ℝ) ≤ m := by
          have := Nat.le_of_lt_add_one (Nat.lt_floor_add_one _)
          simp at this
          have hp' : (p : ℝ) ≤
              (m : ℝ) ^ ((1 : ℝ) / 1) := by
            exact le_trans (by exact_mod_cast hm') this
          simpa using hp'
        exact_mod_cast hfloor
      · rintro ⟨hm', hp⟩
        refine ⟨⟨hp.pos, ?_⟩, hp⟩
        apply Nat.le_floor
        simp
        exact_mod_cast hm'
    · intro p _
      simp
  · apply Finset.sum_congr rfl
    intro k _
    rfl

end GppMertensPairSplit

#print axioms GppMertensPairSplit.sum_eq_prime_add_excess

namespace GppPrimeMertensRatioAssembly

open Filter Topology ArithmeticFunction

theorem prime_ratio_tendsto_one_of_excess_bound
    (K : ℝ)
    (hexcess : ∀ m : ℕ, 2 ≤ m →
      (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤ K) :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        Real.log m)
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m)
      atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => (Real.log m)⁻¹)
      atTop (𝓝 0) := hlog.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ _ _
  · have h := GppMertensRatio.mertens_div_log_tendsto_one.sub
      (tendsto_const_nhds.mul hinv)
    simpa using h
  · exact GppMertensRatio.mertens_div_log_tendsto_one
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hsplit := GppMertensPairSplit.sum_eq_prime_add_excess hm
    have hex := hexcess m hm
    have hlogpos : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hprime :
        (∑ d ∈ Finset.Ioc 0 m, Λ d / d) - K ≤
          ∑ p ∈ Nat.primesLE m, Real.log p / p := by
      rw [hsplit]; linarith
    have hdiv := div_le_div_of_nonneg_right hprime hlogpos.le
    calc
      (∑ d ∈ Finset.Ioc 0 m, Λ d / d) / Real.log m -
          K * (Real.log m)⁻¹ =
        ((∑ d ∈ Finset.Ioc 0 m, Λ d / d) - K) /
          Real.log m := by field_simp; ring
      _ ≤ (∑ p ∈ Nat.primesLE m, Real.log p / p) /
          Real.log m := hdiv
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hsplit := GppMertensPairSplit.sum_eq_prime_add_excess hm
    have hexnn :
        0 ≤ ∑ k ∈ Finset.Icc 2
            ⌊Real.log m / Real.log 2⌋₊,
          ∑ p ∈ (Finset.Ioc 0
              ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
            Real.log p / (p : ℝ) ^ k := by
      apply Finset.sum_nonneg
      intro k _
      apply Finset.sum_nonneg
      intro p hp
      have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
      have hlogp : 0 ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpprime.one_le)
      positivity
    have hlogpos : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    apply div_le_div_of_nonneg_right _ hlogpos.le
    rw [hsplit]; linarith

end GppPrimeMertensRatioAssembly

#print axioms
  GppPrimeMertensRatioAssembly.prime_ratio_tendsto_one_of_excess_bound

namespace GppMertensExcessInjection

theorem excess_le_product {m : ℕ} :
    (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤
      ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        Real.log pk.1 / (pk.1 : ℝ) ^ pk.2 := by
  rw [Finset.sum_filter]
  rw [Finset.sum_product_right]
  apply Finset.sum_le_sum
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hple : p ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊ :=
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    refine Nat.mem_primesLE.2 ⟨?_, hpprime⟩
    by_contra hgt
    push_neg at hgt
    have hroot : (m : ℝ) ^ ((1 : ℝ) / k) ≤ m := by
      by_cases hm : (m : ℝ) ≤ 1
      · have h1 : (m : ℝ) ^ ((1 : ℝ) / k) ≤ 1 := by
          apply Real.rpow_le_one (Nat.cast_nonneg m) hm
          positivity
        by_cases hm0 : m = 0
        · simp [hm0]
        · have : (1 : ℝ) ≤ m := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
          linarith
      · push_neg at hm
        have h := Real.rpow_le_rpow_of_exponent_le hm.le
          (show (1 : ℝ) / k ≤ 1 by
            rw [div_le_one (by positivity)]
            exact_mod_cast hk2.trans' (by norm_num))
        simpa using h
    have hp_le : (p : ℝ) ≤ m :=
      le_trans (by exact_mod_cast hple)
        (le_trans (Nat.floor_le (by positivity)) hroot)
    have : (m : ℝ) < p := by exact_mod_cast hgt
    linarith
  · intro p hp _
    have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
    have hlogp : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    by_cases hpk : p ^ k ≤ m
    · simp [hpk]
      positivity
    · simp [hpk]
  · intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hple : p ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊ :=
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    have hpk : p ^ k ≤ m := by
      by_contra hgt
      push_neg at hgt
      have hroot : (m : ℝ) ^ ((1 : ℝ) / k) < p := by
        rw [Real.rpow_lt_iff_left (Nat.cast_nonneg m)
          (by positivity)]
        · have : (m : ℝ) < p ^ k := by exact_mod_cast hgt
          convert this using 1
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul (by positivity)]
          field_simp
        · positivity
      have hp_le : (p : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k) :=
        le_trans (by exact_mod_cast hple)
          (Nat.floor_le (by positivity))
      linarith
    simp [hpk]

end GppMertensExcessInjection

#print axioms GppMertensExcessInjection.excess_le_product

namespace GppMertensExcessProductBound

theorem product_le_double_sum {m : ℕ} :
    (∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊).filter
            (fun pk => pk.1 ^ pk.2 ≤ m),
        Real.log pk.1 / (pk.1 : ℝ) ^ pk.2) ≤
      ∑ p ∈ Nat.primesLE m,
        ∑ k ∈ Finset.Icc 2
            ⌊Real.log m / Real.log 2⌋₊,
          Real.log p / (p : ℝ) ^ k := by
  calc
    _ ≤ ∑ pk ∈ Nat.primesLE m ×ˢ Finset.Icc 2
            ⌊Real.log m / Real.log 2⌋₊,
          Real.log pk.1 / (pk.1 : ℝ) ^ pk.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro pk hpk _
          have hpprime : pk.1.Prime :=
            (Nat.mem_primesLE.1 (Finset.mem_product.1 hpk).1).2
          have hlogp : 0 ≤ Real.log pk.1 :=
            Real.log_nonneg (by exact_mod_cast hpprime.one_le)
          positivity
        · intro pk _
          rfl
    _ = ∑ p ∈ Nat.primesLE m,
          ∑ k ∈ Finset.Icc 2
              ⌊Real.log m / Real.log 2⌋₊,
            Real.log p / (p : ℝ) ^ k := by
        rw [Finset.sum_product]

end GppMertensExcessProductBound

#print axioms GppMertensExcessProductBound.product_le_double_sum

namespace GppMertensGeometricBound

theorem inner_sum_le {p N : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.Icc 2 N, Real.log p / (p : ℝ) ^ k) ≤
      Real.log p / (p * (p - 1 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < p := by linarith
  have hlogp : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  by_cases hN : N < 2
  · have hempty : Finset.Icc 2 N = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty]
    simp
    positivity
  · push_neg at hN
    have hformula :
        (∑ k ∈ Finset.Icc 2 N, Real.log p / (p : ℝ) ^ k) =
          (Real.log p / (p * (p - 1 : ℝ))) *
            (1 - (p : ℝ) ^ (-(N : ℤ) + 1)) := by
      induction N, hN using Nat.le_induction with
      | base =>
          norm_num
          field_simp
          ring
      | succ N hN ih =>
          rw [← Finset.sum_Icc_succ_top hN, ih]
          field_simp
          ring_nf
          rw [zpow_add₀ (by positivity)]
          field_simp
          ring
    rw [hformula]
    have hboundnn :
        0 ≤ Real.log p / (p * (p - 1 : ℝ)) := by positivity
    have hfactor :
        1 - (p : ℝ) ^ (-(N : ℤ) + 1) ≤ 1 := by
      have : 0 ≤ (p : ℝ) ^ (-(N : ℤ) + 1) := by positivity
      linarith
    calc
      (Real.log p / (p * (p - 1 : ℝ))) *
          (1 - (p : ℝ) ^ (-(N : ℤ) + 1)) ≤
        (Real.log p / (p * (p - 1 : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hfactor hboundnn
      _ = Real.log p / (p * (p - 1 : ℝ)) := mul_one _

end GppMertensGeometricBound

#print axioms GppMertensGeometricBound.inner_sum_le

namespace GppMertensExcessPrimeSum

theorem excess_le_prime_sum {m : ℕ} :
    (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤
      ∑ p ∈ Nat.primesLE m,
        Real.log p / (p * (p - 1 : ℝ)) := by
  calc
    _ ≤ ∑ pk ∈ (Nat.primesLE m ×ˢ Finset.Icc 2
            ⌊Real.log m / Real.log 2⌋₊).filter
              (fun pk => pk.1 ^ pk.2 ≤ m),
          Real.log pk.1 / (pk.1 : ℝ) ^ pk.2 :=
        GppMertensExcessInjection.excess_le_product
    _ ≤ ∑ p ∈ Nat.primesLE m,
          ∑ k ∈ Finset.Icc 2
              ⌊Real.log m / Real.log 2⌋₊,
            Real.log p / (p : ℝ) ^ k :=
        GppMertensExcessProductBound.product_le_double_sum
    _ ≤ ∑ p ∈ Nat.primesLE m,
          Real.log p / (p * (p - 1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact GppMertensGeometricBound.inner_sum_le
          (Nat.mem_primesLE.1 hp).2

end GppMertensExcessPrimeSum

#print axioms GppMertensExcessPrimeSum.excess_le_prime_sum

namespace GppMertensExcessSummable

theorem term_le {p : ℕ} (hp : p.Prime) :
    Real.log p / (p * (p - 1 : ℝ)) ≤
      2 * (Real.log p / Real.sqrt (p ^ 3)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < p := by linarith
  have hlogp : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hden : Real.sqrt ((p ^ 3 : ℕ) : ℝ) ≤
      2 * (p * (p - 1 : ℝ)) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [Nat.cast_pow]
      nlinarith [sq_nonneg ((p : ℝ) - 2), hp2]
  rw [show (2 * (Real.log p / Real.sqrt (p ^ 3))) =
      (2 * Real.log p) / Real.sqrt (p ^ 3) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hden hlogp]

theorem exists_prime_sum_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m,
        Real.log p / (p * (p - 1 : ℝ)) ≤ K := by
  obtain ⟨K, hK⟩ := GppSummableHigherPower.exists_sum_bound
  refine ⟨2 * K, fun m => ?_⟩
  calc
    ∑ p ∈ Nat.primesLE m,
          Real.log p / (p * (p - 1 : ℝ)) ≤
        ∑ p ∈ Nat.primesLE m,
          2 * (Real.log p / Real.sqrt (p ^ 3)) :=
      Finset.sum_le_sum fun p hp =>
        term_le (Nat.mem_primesLE.1 hp).2
    _ = 2 * ∑ p ∈ Nat.primesLE m,
          Real.log p / Real.sqrt (p ^ 3) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * K :=
        mul_le_mul_of_nonneg_left (hK m) (by norm_num)

end GppMertensExcessSummable

#print axioms GppMertensExcessSummable.term_le
#print axioms GppMertensExcessSummable.exists_prime_sum_bound

namespace GppPrimeMertensRatio

open Filter Topology

theorem prime_mertens_ratio_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        Real.log m)
      atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ :=
    GppMertensExcessSummable.exists_prime_sum_bound
  apply GppPrimeMertensRatioAssembly.prime_ratio_tendsto_one_of_excess_bound K
  intro m _
  exact le_trans GppMertensExcessPrimeSum.excess_le_prime_sum (hK m)

end GppPrimeMertensRatio

#print axioms GppPrimeMertensRatio.prime_mertens_ratio_tendsto_one

namespace GppPrimeMertensTendsto

open Filter Topology

theorem prime_mertens_tendsto_atTop :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, Real.log p / p)
      atTop atTop := by
  have hlog : Tendsto (fun m : ℕ => Real.log m)
      atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Filter.Tendsto.pos_mul_atTop
    (by norm_num : (0 : ℝ) < 1)
    GppPrimeMertensRatio.prime_mertens_ratio_tendsto_one hlog
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hlogpos : Real.log m ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
  field_simp

end GppPrimeMertensTendsto

#print axioms GppPrimeMertensTendsto.prime_mertens_tendsto_atTop

namespace GppPrimeMertensDifference

open Filter Topology ArithmeticFunction

theorem exists_difference_bound :
    ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
      |(∑ p ∈ Nat.primesLE m, Real.log p / p) -
          Real.log m| ≤ K := by
  obtain ⟨K, hK⟩ :=
    GppMertensExcessSummable.exists_prime_sum_bound
  refine ⟨|K| + (Real.log 4 + 4), ?_⟩
  filter_upwards [GppMertensDifferenceBound.mertens_sub_log_bound,
    eventually_ge_atTop 2] with m hdiff hm
  have hsplit := GppMertensPairSplit.sum_eq_prime_add_excess hm
  have hexcess_le :
      (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤ K :=
    le_trans GppMertensExcessPrimeSum.excess_le_prime_sum (hK m)
  have hexcess_nonneg :
      0 ≤ ∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
    have hlogp : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    positivity
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith [le_abs_self K, neg_abs_le K]

end GppPrimeMertensDifference

#print axioms GppPrimeMertensDifference.exists_difference_bound

namespace GppPrimeMertensWindow

open Filter Topology

theorem prime_mertens_window :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        Real.log m)
        atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, Real.log p / p)
        atTop atTop ∧
    ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
      |(∑ p ∈ Nat.primesLE m, Real.log p / p) -
          Real.log m| ≤ K :=
  ⟨GppPrimeMertensRatio.prime_mertens_ratio_tendsto_one,
   GppPrimeMertensTendsto.prime_mertens_tendsto_atTop,
   GppPrimeMertensDifference.exists_difference_bound⟩

end GppPrimeMertensWindow

#print axioms GppPrimeMertensWindow.prime_mertens_window

namespace GppPrimeMertensRatioWindowSharp

open Filter Topology

theorem prime_mertens_ratio_window_sharp :
    ∀ᶠ m : ℕ in atTop,
      1 / 2 ≤
        (∑ p ∈ Nat.primesLE m, Real.log p / p) /
          Real.log m ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
          Real.log m ≤ 3 / 2 := by
  have h :=
    (Metric.tendsto_atTop.1
      GppPrimeMertensRatio.prime_mertens_ratio_tendsto_one)
      (1 / 2) (by norm_num)
  filter_upwards [h] with m hm
  rw [Real.dist_eq, abs_lt] at hm
  constructor <;> linarith

end GppPrimeMertensRatioWindowSharp

#print axioms GppPrimeMertensRatioWindowSharp.prime_mertens_ratio_window_sharp

namespace GppPrimeMertensBounds

open Filter Topology

theorem prime_mertens_bounds :
    ∀ᶠ m : ℕ in atTop,
      (1 / 2) * Real.log m ≤
        ∑ p ∈ Nat.primesLE m, Real.log p / p ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p) ≤
        (3 / 2) * Real.log m := by
  filter_upwards
    [GppPrimeMertensRatioWindowSharp.prime_mertens_ratio_window_sharp,
     eventually_ge_atTop 2] with m hm h2m
  have hlogpos : 0 < Real.log m :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  constructor
  · have h := mul_le_mul_of_nonneg_right hm.1 hlogpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hlogpos)] at h
  · have h := mul_le_mul_of_nonneg_right hm.2 hlogpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hlogpos)] at h

end GppPrimeMertensBounds

#print axioms GppPrimeMertensBounds.prime_mertens_bounds

namespace GppPrimeReciprocalLower

open Filter Topology

theorem prime_reciprocal_lower :
    ∀ᶠ m : ℕ in atTop,
      1 / 2 ≤ ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p := by
  filter_upwards
    [GppPrimeMertensBounds.prime_mertens_bounds,
     eventually_ge_atTop 2] with m hm h2m
  have hlogpos : 0 < Real.log m :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hterm : ∀ p ∈ Nat.primesLE m,
      Real.log p / p ≤ Real.log m * (1 / p) := by
    intro p hp
    have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
    have hple : p ≤ m := (Nat.mem_primesLE.1 hp).1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hlogle : Real.log p ≤ Real.log m :=
      Real.log_le_log hppos (by exact_mod_cast hple)
    rw [mul_one_div, div_le_div_iff_of_pos_right hppos]
    exact hlogle
  have hsum :
      (∑ p ∈ Nat.primesLE m, Real.log p / p) ≤
        Real.log m * ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have h := le_trans hm.1 hsum
  rw [← div_le_iff₀ hlogpos] at h
  simpa [mul_div_cancel_left₀ _ (ne_of_gt hlogpos)] using h

end GppPrimeReciprocalLower

#print axioms GppPrimeReciprocalLower.prime_reciprocal_lower

namespace GppPrimeReciprocalUpper

open Filter Topology

theorem prime_reciprocal_upper :
    ∀ᶠ m : ℕ in atTop,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) ≤
        3 * Real.log m := by
  filter_upwards
    [GppPrimeMertensBounds.prime_mertens_bounds] with m hm
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hterm : ∀ p ∈ Nat.primesLE m,
      (1 : ℝ) / p ≤ 2 * (Real.log p / p) := by
    intro p hp
    have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hlogp : Real.log 2 ≤ Real.log p :=
      Real.log_le_log (by norm_num)
        (by exact_mod_cast hpprime.two_le)
    rw [show 2 * (Real.log p / p) = (2 * Real.log p) / p by ring,
      div_le_div_iff_of_pos_right hppos]
    linarith
  have hsum :
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) ≤
        2 * ∑ p ∈ Nat.primesLE m, Real.log p / p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  linarith [hm.2]

end GppPrimeReciprocalUpper

#print axioms GppPrimeReciprocalUpper.prime_reciprocal_upper

namespace GppPrimeReciprocalWindow

open Filter Topology

theorem prime_reciprocal_window :
    ∀ᶠ m : ℕ in atTop,
      1 / 2 ≤ ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ∧
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) ≤
        3 * Real.log m := by
  filter_upwards
    [GppPrimeReciprocalLower.prime_reciprocal_lower,
     GppPrimeReciprocalUpper.prime_reciprocal_upper]
    with m hlow hup
  exact ⟨hlow, hup⟩

end GppPrimeReciprocalWindow

#print axioms GppPrimeReciprocalWindow.prime_reciprocal_window

namespace GppPrimeSquareReciprocalBound

theorem exists_square_reciprocal_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ :=
    GppMertensExcessSummable.exists_prime_sum_bound
  refine ⟨2 * K, fun m => ?_⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  calc
    ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2 ≤
        ∑ p ∈ Nat.primesLE m,
          2 * (Real.log p / (p * (p - 1 : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
      have hppos : (0 : ℝ) < p := by linarith
      have hlogp : Real.log 2 ≤ Real.log p :=
        Real.log_le_log (by norm_num)
          (by exact_mod_cast hpprime.two_le)
      rw [show 2 * (Real.log p / (p * (p - 1 : ℝ))) =
          (2 * Real.log p) / (p * (p - 1 : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hlogp, hlog2, hp2]
    _ = 2 * ∑ p ∈ Nat.primesLE m,
          Real.log p / (p * (p - 1 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * K :=
        mul_le_mul_of_nonneg_left (hK m) (by norm_num)

end GppPrimeSquareReciprocalBound

#print axioms GppPrimeSquareReciprocalBound.exists_square_reciprocal_bound

namespace GppPrimeLogSquareBound

theorem exists_log_square_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ :=
    GppMertensExcessSummable.exists_prime_sum_bound
  refine ⟨2 * K, fun m => ?_⟩
  calc
    ∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2 ≤
        ∑ p ∈ Nat.primesLE m,
          2 * (Real.log p / (p * (p - 1 : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpprime : p.Prime := (Nat.mem_primesLE.1 hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
      have hppos : (0 : ℝ) < p := by linarith
      have hlogp : 0 ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpprime.one_le)
      rw [show 2 * (Real.log p / (p * (p - 1 : ℝ))) =
          (2 * Real.log p) / (p * (p - 1 : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hlogp hppos.le]
    _ = 2 * ∑ p ∈ Nat.primesLE m,
          Real.log p / (p * (p - 1 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * K :=
        mul_le_mul_of_nonneg_left (hK m) (by norm_num)

end GppPrimeLogSquareBound

#print axioms GppPrimeLogSquareBound.exists_log_square_bound

namespace GppPrimeSummableWindow

theorem exists_summable_window :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2) ≤ K := by
  obtain ⟨K₁, hK₁⟩ :=
    GppPrimeSquareReciprocalBound.exists_square_reciprocal_bound
  obtain ⟨K₂, hK₂⟩ :=
    GppPrimeLogSquareBound.exists_log_square_bound
  refine ⟨|K₁| + |K₂|, fun m => ⟨?_, ?_⟩⟩
  · exact le_trans (hK₁ m)
      (by linarith [le_abs_self K₁, abs_nonneg K₂])
  · exact le_trans (hK₂ m)
      (by linarith [le_abs_self K₂, abs_nonneg K₁])

end GppPrimeSummableWindow

#print axioms GppPrimeSummableWindow.exists_summable_window

namespace GppMertensExcessBound

theorem exists_excess_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤ K := by
  obtain ⟨K, hK⟩ :=
    GppMertensExcessSummable.exists_prime_sum_bound
  exact ⟨K, fun m =>
    le_trans GppMertensExcessPrimeSum.excess_le_prime_sum (hK m)⟩

end GppMertensExcessBound

#print axioms GppMertensExcessBound.exists_excess_bound

namespace GppMertensExcessWindow

theorem exists_excess_window :
    ∃ K : ℝ, ∀ m : ℕ,
      0 ≤ (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ∧
      (∑ k ∈ Finset.Icc 2
          ⌊Real.log m / Real.log 2⌋₊,
        ∑ p ∈ (Finset.Ioc 0
            ⌊(m : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime,
          Real.log p / (p : ℝ) ^ k) ≤ K := by
  obtain ⟨K, hK⟩ := GppMertensExcessBound.exists_excess_bound
  refine ⟨K, fun m => ⟨?_, hK m⟩⟩
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro p hp
  have hpprime : p.Prime := (Finset.mem_filter.1 hp).2
  exact div_nonneg
    (Real.log_nonneg (by exact_mod_cast hpprime.one_le))
    (by positivity)

end GppMertensExcessWindow

#print axioms GppMertensExcessWindow.exists_excess_window

namespace GppPrimeMertensLeLambda

open ArithmeticFunction

theorem prime_le_lambda {m : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ Nat.primesLE m, Real.log p / p ≤
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d := by
  obtain ⟨K, hK⟩ := GppMertensExcessWindow.exists_excess_window
  rw [GppMertensPairSplit.sum_eq_prime_add_excess hm]
  have hexcess := (hK m).1
  linarith

end GppPrimeMertensLeLambda

#print axioms GppPrimeMertensLeLambda.prime_le_lambda

namespace GppLambdaMertensLePrimeAdd

open ArithmeticFunction

theorem exists_lambda_le_prime_add :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d ≤
        (∑ p ∈ Nat.primesLE m, Real.log p / p) + K := by
  obtain ⟨K, hK⟩ := GppMertensExcessWindow.exists_excess_window
  refine ⟨K, fun m hm => ?_⟩
  rw [GppMertensPairSplit.sum_eq_prime_add_excess hm]
  have hexcess := (hK m).2
  linarith

end GppLambdaMertensLePrimeAdd

#print axioms GppLambdaMertensLePrimeAdd.exists_lambda_le_prime_add

namespace GppMertensSandwich

open ArithmeticFunction

theorem exists_mertens_sandwich :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      (∑ p ∈ Nat.primesLE m, Real.log p / p) ≤
        ∑ d ∈ Finset.Ioc 0 m, Λ d / d ∧
      ∑ d ∈ Finset.Ioc 0 m, Λ d / d ≤
        (∑ p ∈ Nat.primesLE m, Real.log p / p) + K := by
  obtain ⟨K, hK⟩ :=
    GppLambdaMertensLePrimeAdd.exists_lambda_le_prime_add
  exact ⟨K, fun m hm =>
    ⟨GppPrimeMertensLeLambda.prime_le_lambda hm, hK m hm⟩⟩

end GppMertensSandwich

#print axioms GppMertensSandwich.exists_mertens_sandwich

namespace GppMertensDifferencePrimeLambda

open ArithmeticFunction

theorem exists_difference_bound :
    ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
      |(∑ d ∈ Finset.Ioc 0 m, Λ d / d) -
        ∑ p ∈ Nat.primesLE m, Real.log p / p| ≤ K := by
  obtain ⟨K, hK⟩ := GppMertensSandwich.exists_mertens_sandwich
  refine ⟨|K|, fun m hm => ?_⟩
  obtain ⟨hlow, hup⟩ := hK m hm
  rw [abs_le]
  constructor <;> linarith [le_abs_self K, neg_abs_le K]

end GppMertensDifferencePrimeLambda

#print axioms GppMertensDifferencePrimeLambda.exists_difference_bound

namespace GppLambdaPrimeMertensRatio

open Filter Topology ArithmeticFunction

theorem lambda_div_prime_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m, Λ d / d) /
        ∑ p ∈ Nat.primesLE m, Real.log p / p)
      atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := GppMertensSandwich.exists_mertens_sandwich
  have hprime :=
    GppPrimeMertensTendsto.prime_mertens_tendsto_atTop
  have hupper : Tendsto (fun m : ℕ =>
      1 + |K| / ∑ p ∈ Nat.primesLE m, Real.log p / p)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (hprime.const_div_atTop |K|)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 2,
      hprime.eventually_ge_atTop 1] with m hm hpm
    obtain ⟨hlow, -⟩ := hK m hm
    rw [le_div_iff₀ (by linarith : (0:ℝ) <
      ∑ p ∈ Nat.primesLE m, Real.log p / p)]
    simpa using hlow
  · filter_upwards [eventually_ge_atTop 2,
      hprime.eventually_ge_atTop 1] with m hm hpm
    obtain ⟨-, hup⟩ := hK m hm
    have hppos : (0:ℝ) <
        ∑ p ∈ Nat.primesLE m, Real.log p / p := by linarith
    rw [div_le_iff₀ hppos]
    have hKle : K ≤ |K| := le_abs_self K
    field_simp
    nlinarith [hup, hKle, hppos]

end GppLambdaPrimeMertensRatio

#print axioms GppLambdaPrimeMertensRatio.lambda_div_prime_tendsto_one

namespace GppPrimeLambdaMertensRatio

open Filter Topology ArithmeticFunction

theorem prime_div_lambda_tendsto_one :
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        ∑ d ∈ Finset.Ioc 0 m, Λ d / d)
      atTop (𝓝 1) := by
  have h :=
    GppLambdaPrimeMertensRatio.lambda_div_prime_tendsto_one.inv₀
      (by norm_num)
  simpa [div_eq_mul_inv, mul_comm] using h

end GppPrimeLambdaMertensRatio

#print axioms GppPrimeLambdaMertensRatio.prime_div_lambda_tendsto_one

namespace GppMertensRatioWindowBoth

open Filter Topology ArithmeticFunction

theorem mertens_ratio_window :
    Tendsto (fun m : ℕ =>
      (∑ d ∈ Finset.Ioc 0 m, Λ d / d) /
        ∑ p ∈ Nat.primesLE m, Real.log p / p)
      atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ =>
      (∑ p ∈ Nat.primesLE m, Real.log p / p) /
        ∑ d ∈ Finset.Ioc 0 m, Λ d / d)
      atTop (𝓝 1) :=
  ⟨GppLambdaPrimeMertensRatio.lambda_div_prime_tendsto_one,
   GppPrimeLambdaMertensRatio.prime_div_lambda_tendsto_one⟩

end GppMertensRatioWindowBoth

#print axioms GppMertensRatioWindowBoth.mertens_ratio_window

namespace GppPrimeReciprocalLogLower

open Filter Topology

theorem prime_reciprocal_log_lower :
    ∀ᶠ m : ℕ in atTop,
      1 / (2 * Real.log m) ≤
        ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p := by
  filter_upwards
    [GppPrimeMertensBounds.prime_mertens_bounds,
     eventually_ge_atTop 2] with m hm h2m
  obtain ⟨hlow, -⟩ := hm
  have hlog : (0:ℝ) < Real.log m := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < m)
  have hterm :
      (∑ p ∈ Nat.primesLE m, Real.log p / p) ≤
        Real.log m * ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hpm : p ≤ m := Nat.le_of_mem_primesLE hp
    have hlogp : Real.log p ≤ Real.log m := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpm
    have hppos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [div_le_iff₀ hppos]
    calc Real.log p ≤ Real.log m := hlogp
      _ = Real.log m * (1 / p) * p := by field_simp
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log m)]
  nlinarith [hlow, hterm, hlog]

end GppPrimeReciprocalLogLower

#print axioms GppPrimeReciprocalLogLower.prime_reciprocal_log_lower

namespace GppPrimeReciprocalLogWindow

open Filter Topology

theorem prime_reciprocal_log_window :
    ∀ᶠ m : ℕ in atTop,
      1 / (2 * Real.log m) ≤
        ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ∧
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) ≤
        3 * Real.log m := by
  filter_upwards
    [GppPrimeReciprocalLogLower.prime_reciprocal_log_lower,
     GppPrimeReciprocalUpper.prime_reciprocal_upper]
    with m hlow hup
  exact ⟨hlow, hup⟩

end GppPrimeReciprocalLogWindow

#print axioms GppPrimeReciprocalLogWindow.prime_reciprocal_log_window

namespace GppPrimeReciprocalSqrtBlock

open Filter Topology

theorem reciprocal_sqrt_block :
    ∀ᶠ m : ℕ in atTop,
      1 / 4 ≤
        (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) -
          ∑ p ∈ Nat.primesLE (Nat.sqrt m), (1 : ℝ) / p := by
  obtain ⟨K, hK⟩ :=
    GppPrimeMertensDifference.exists_difference_bound
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b ^ 2)] with m hm
    exact Nat.le_sqrt'.2 hm
  have hlog : Tendsto (fun m : ℕ => Real.log m)
      atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hK, hK.comp hsqrt,
    hlog.eventually_ge_atTop (8 * |K| + 8),
    eventually_ge_atTop 2] with m hm hs hlogm h2m
  rw [abs_le] at hm hs
  have hlogpos : (0:ℝ) < Real.log m := by linarith [abs_nonneg K]
  have hlogsqrt : Real.log (Nat.sqrt m) ≤ Real.log m / 2 := by
    calc Real.log (Nat.sqrt m) ≤ Real.log (Real.sqrt m) := by
          apply Real.log_le_log (by positivity)
          exact Real.nat_sqrt_le_real_sqrt
      _ = Real.log m / 2 := Real.log_sqrt (by positivity)
  have hsub : Nat.primesLE (Nat.sqrt m) ⊆ Nat.primesLE m :=
    Nat.primesLE_mono (Nat.sqrt_le_self m)
  have hPdiff :
      (∑ p ∈ Nat.primesLE m \ Nat.primesLE (Nat.sqrt m),
        Real.log p / p) =
      (∑ p ∈ Nat.primesLE m, Real.log p / p) -
        ∑ p ∈ Nat.primesLE (Nat.sqrt m), Real.log p / p := by
    rw [← Finset.sum_sdiff hsub]
    ring
  have hRdiff :
      (∑ p ∈ Nat.primesLE m \ Nat.primesLE (Nat.sqrt m),
        (1 : ℝ) / p) =
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) -
        ∑ p ∈ Nat.primesLE (Nat.sqrt m), (1 : ℝ) / p := by
    rw [← Finset.sum_sdiff hsub]
    ring
  have hterm :
      (∑ p ∈ Nat.primesLE m \ Nat.primesLE (Nat.sqrt m),
        Real.log p / p) ≤
      Real.log m *
        ∑ p ∈ Nat.primesLE m \ Nat.primesLE (Nat.sqrt m),
          (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpm : p ≤ m :=
      Nat.le_of_mem_primesLE (Finset.mem_sdiff.1 hp).1
    have hp2 : 2 ≤ p :=
      Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.1 hp).1
    have hlogp : Real.log p ≤ Real.log m := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpm
    have hppos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [div_le_iff₀ hppos]
    calc Real.log p ≤ Real.log m := hlogp
      _ = Real.log m * (1 / p) * p := by field_simp
  rw [hPdiff] at hterm
  rw [hRdiff] at hterm
  have hKle : K ≤ |K| := le_abs_self K
  have hKge : -|K| ≤ K := neg_abs_le K
  by_contra hlt
  push_neg at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hlogpos
  nlinarith [hm.1, hm.2, hs.1, hs.2, hlogsqrt, hterm,
    hlogm, hlogpos, hKle, hKge, abs_nonneg K, hmul]

end GppPrimeReciprocalSqrtBlock

#print axioms GppPrimeReciprocalSqrtBlock.reciprocal_sqrt_block

namespace GppPrimeReciprocalSqrtBlockTwo

open Filter Topology

theorem reciprocal_sqrt_block_two :
    ∀ᶠ m : ℕ in atTop,
      1 / 2 ≤
        (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) -
          ∑ p ∈ Nat.primesLE (Nat.sqrt (Nat.sqrt m)), (1 : ℝ) / p := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b ^ 2)] with m hm
    exact Nat.le_sqrt'.2 hm
  filter_upwards
    [GppPrimeReciprocalSqrtBlock.reciprocal_sqrt_block,
     GppPrimeReciprocalSqrtBlock.reciprocal_sqrt_block.comp hsqrt]
    with m h1 h2
  linarith

end GppPrimeReciprocalSqrtBlockTwo

#print axioms GppPrimeReciprocalSqrtBlockTwo.reciprocal_sqrt_block_two

namespace GppPrimeReciprocalSqrtIterate

open Filter Topology

theorem reciprocal_sqrt_iterate (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (k : ℝ) / 4 ≤
        (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) -
          ∑ p ∈ Nat.primesLE (Nat.sqrt^[k] m), (1 : ℝ) / p := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b ^ 2)] with m hm
    exact Nat.le_sqrt'.2 hm
  induction k with
  | zero =>
      filter_upwards with m
      simp
  | succ k ih =>
      filter_upwards
        [GppPrimeReciprocalSqrtBlock.reciprocal_sqrt_block,
         ih.comp hsqrt] with m h1 h2
      rw [Function.iterate_succ_apply']
      push_cast
      linarith

end GppPrimeReciprocalSqrtIterate

#print axioms GppPrimeReciprocalSqrtIterate.reciprocal_sqrt_iterate

namespace GppPrimeReciprocalTendsto

open Filter Topology

theorem prime_reciprocal_tendsto_atTop :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p)
      atTop atTop := by
  rw [tendsto_atTop]
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * C)
  filter_upwards
    [GppPrimeReciprocalSqrtIterate.reciprocal_sqrt_iterate k]
    with m hm
  have hnonneg :
      0 ≤ ∑ p ∈ Nat.primesLE (Nat.sqrt^[k] m), (1 : ℝ) / p := by
    apply Finset.sum_nonneg
    intro p _
    positivity
  have hkC : C ≤ (k : ℝ) / 4 := by linarith
  linarith

end GppPrimeReciprocalTendsto

#print axioms GppPrimeReciprocalTendsto.prime_reciprocal_tendsto_atTop

namespace GppPrimeReciprocalTendstoWindow

open Filter Topology

theorem prime_reciprocal_tendsto_window :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p)
      atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p) ≤
        3 * Real.log m :=
  ⟨GppPrimeReciprocalTendsto.prime_reciprocal_tendsto_atTop,
   GppPrimeReciprocalUpper.prime_reciprocal_upper⟩

end GppPrimeReciprocalTendstoWindow

#print axioms GppPrimeReciprocalTendstoWindow.prime_reciprocal_tendsto_window

namespace GppPrimeThreeHalfBound

theorem exists_three_half_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3) ≤ K := by
  obtain ⟨K, hK⟩ := GppSummableHigherPower.exists_sum_bound
  refine ⟨2 * |K|, fun m => ?_⟩
  calc ∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3)
      ≤ ∑ p ∈ Nat.primesLE m,
          2 * (Real.log p / Real.sqrt (p ^ 3)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hlog : (1 : ℝ) / 2 ≤ Real.log p := by
          have h2 : Real.log 2 ≤ Real.log p := by
            apply Real.log_le_log (by norm_num)
            exact_mod_cast hp2
          have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
            have h := Real.log_two_gt_d9
            norm_num at h ⊢
            linarith
          linarith
        have hsqrt : (0 : ℝ) < Real.sqrt (p ^ 3) := by
          apply Real.sqrt_pos.2
          positivity
        rw [div_le_iff₀ hsqrt]
        calc (1 : ℝ) ≤ 2 * Real.log p := by linarith
          _ = 2 * (Real.log p / Real.sqrt (p ^ 3)) *
              Real.sqrt (p ^ 3) := by field_simp
    _ = 2 * ∑ p ∈ Nat.primesLE m,
          Real.log p / Real.sqrt (p ^ 3) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * |K| := by
        have h := hK m
        nlinarith [le_abs_self K]

end GppPrimeThreeHalfBound

#print axioms GppPrimeThreeHalfBound.exists_three_half_bound

namespace GppPrimeSummableWindowThree

theorem exists_summable_window_three :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3)) ≤ K := by
  obtain ⟨K₁, hK₁⟩ :=
    GppPrimeSummableWindow.exists_summable_window
  obtain ⟨K₂, hK₂⟩ :=
    GppPrimeThreeHalfBound.exists_three_half_bound
  refine ⟨|K₁| + |K₂|, fun m => ⟨?_, ?_, ?_⟩⟩
  · have h := (hK₁ m).1
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := (hK₁ m).2
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := hK₂ m
    nlinarith [le_abs_self K₂, abs_nonneg K₁]

end GppPrimeSummableWindowThree

#print axioms GppPrimeSummableWindowThree.exists_summable_window_three

namespace GppPrimeLogSquaredBound

theorem exists_log_squared_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ 2 / p ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ := GppPrimeThreeHalfBound.exists_three_half_bound
  refine ⟨16 * |K|, fun m => ?_⟩
  calc ∑ p ∈ Nat.primesLE m, (Real.log p) ^ 2 / p ^ 2
      ≤ ∑ p ∈ Nat.primesLE m,
          16 * (1 / Real.sqrt (p ^ 3)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hlognn : 0 ≤ Real.log p := by
          apply Real.log_nonneg
          exact_mod_cast hp2.trans' (by norm_num)
        have hlog := GppSummableHigherPower.log_le_four_rpow_quarter hppos
        have hquarter : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le,
            Real.sqrt_eq_rpow]
          norm_num
        have hlogsq : (Real.log p) ^ 2 ≤ 16 * Real.sqrt p := by
          have h := pow_le_pow_left₀ hlognn hlog 2
          rw [mul_pow, hquarter] at h
          nlinarith
        have hsqrt3 : Real.sqrt ((p ^ 3 : ℕ) : ℝ) =
            p * Real.sqrt p := by
          rw [Nat.cast_pow, show (p : ℝ) ^ 3 = p ^ 2 * p by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hppos.le]
        rw [hsqrt3, div_le_iff₀ (by positivity : (0:ℝ) < p ^ 2)]
        have hmul : (Real.log p) ^ 2 ≤
            16 * (1 / (p * Real.sqrt p)) * p ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
            (0:ℝ) < p * Real.sqrt p)]
          have h1 : (Real.log p) ^ 2 * (p * Real.sqrt p) ≤
              (16 * Real.sqrt p) * (p * Real.sqrt p) :=
            mul_le_mul_of_nonneg_right hlogsq (by positivity)
          have hs : Real.sqrt p * Real.sqrt p = p :=
            Real.mul_self_sqrt hppos.le
          have h2 : (16 * Real.sqrt p) * (p * Real.sqrt p) =
              16 * p ^ 2 := by
            calc (16 * Real.sqrt p) * (p * Real.sqrt p)
                = 16 * p * (Real.sqrt p * Real.sqrt p) := by ring
              _ = 16 * p ^ 2 := by rw [hs]; ring
          linarith
        exact hmul
    _ = 16 * ∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3) := by
        rw [Finset.mul_sum]
    _ ≤ 16 * |K| := by
        have h := hK m
        nlinarith [le_abs_self K]

end GppPrimeLogSquaredBound

#print axioms GppPrimeLogSquaredBound.exists_log_squared_bound

namespace GppPrimeSummableWindowFour

theorem exists_summable_window_four :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3)) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, (Real.log p) ^ 2 / p ^ 2) ≤ K := by
  obtain ⟨K₁, hK₁⟩ :=
    GppPrimeSummableWindowThree.exists_summable_window_three
  obtain ⟨K₂, hK₂⟩ :=
    GppPrimeLogSquaredBound.exists_log_squared_bound
  refine ⟨|K₁| + |K₂|, fun m => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := (hK₁ m).1
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := (hK₁ m).2.1
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := (hK₁ m).2.2
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := hK₂ m
    nlinarith [le_abs_self K₂, abs_nonneg K₁]

end GppPrimeSummableWindowFour

#print axioms GppPrimeSummableWindowFour.exists_summable_window_four

namespace GppPrimeFiveQuarterBound

theorem exists_five_quarter_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ (5 / 4 : ℝ) ≤ K := by
  have hsumm : Summable fun n : ℕ => 1 / (n : ℝ) ^ (5 / 4 : ℝ) := by
    have h := summable_nat_rpow_inv.2 (show (1:ℝ) < 5 / 4 by norm_num)
    simpa [div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5 / 4)]
      using h
  refine ⟨∑' n : ℕ, 1 / (n : ℝ) ^ (5 / 4 : ℝ), fun m => ?_⟩
  exact hsumm.sum_le_tsum _ (fun n _ => by positivity)

end GppPrimeFiveQuarterBound

#print axioms GppPrimeFiveQuarterBound.exists_five_quarter_bound

namespace GppPrimeLogCubedBound

theorem exists_log_cubed_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ 3 / p ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ := GppPrimeFiveQuarterBound.exists_five_quarter_bound
  refine ⟨64 * |K|, fun m => ?_⟩
  calc ∑ p ∈ Nat.primesLE m, (Real.log p) ^ 3 / p ^ 2
      ≤ ∑ p ∈ Nat.primesLE m,
          64 * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hlognn : 0 ≤ Real.log p := by
          apply Real.log_nonneg
          exact_mod_cast hp2.trans' (by norm_num)
        have hlog := GppSummableHigherPower.log_le_four_rpow_quarter hppos
        have hquarter : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 3 =
            (p : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le]
          norm_num
        have hlogcube : (Real.log p) ^ 3 ≤
            64 * (p : ℝ) ^ (3 / 4 : ℝ) := by
          have h := pow_le_pow_left₀ hlognn hlog 3
          rw [mul_pow, hquarter] at h
          nlinarith
        rw [div_le_iff₀ (by positivity : (0:ℝ) < p ^ 2)]
        have hmul : (Real.log p) ^ 3 ≤
            64 * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) * p ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
            (0:ℝ) < (p : ℝ) ^ (5 / 4 : ℝ))]
          have h1 : (Real.log p) ^ 3 * (p : ℝ) ^ (5 / 4 : ℝ) ≤
              (64 * (p : ℝ) ^ (3 / 4 : ℝ)) *
                (p : ℝ) ^ (5 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hlogcube (by positivity)
          have h2 : (64 * (p : ℝ) ^ (3 / 4 : ℝ)) *
                (p : ℝ) ^ (5 / 4 : ℝ) = 64 * p ^ 2 := by
            rw [mul_assoc, ← Real.rpow_add hppos,
              show (3 / 4 + 5 / 4 : ℝ) = 2 by norm_num,
              Real.rpow_two]
          linarith
        exact hmul
    _ = 64 * ∑ p ∈ Nat.primesLE m,
          1 / (p : ℝ) ^ (5 / 4 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 64 * |K| := by
        have h := hK m
        nlinarith [le_abs_self K]

end GppPrimeLogCubedBound

#print axioms GppPrimeLogCubedBound.exists_log_cubed_bound

namespace GppPrimeSummableWindowSix

theorem exists_summable_window_six :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, 1 / Real.sqrt (p ^ 3)) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, (Real.log p) ^ 2 / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ (5 / 4 : ℝ)) ≤ K ∧
      (∑ p ∈ Nat.primesLE m, (Real.log p) ^ 3 / p ^ 2) ≤ K := by
  obtain ⟨K₁, hK₁⟩ :=
    GppPrimeSummableWindowFour.exists_summable_window_four
  obtain ⟨K₂, hK₂⟩ :=
    GppPrimeFiveQuarterBound.exists_five_quarter_bound
  obtain ⟨K₃, hK₃⟩ :=
    GppPrimeLogCubedBound.exists_log_cubed_bound
  refine ⟨|K₁| + |K₂| + |K₃|, fun m => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := (hK₁ m).1
    nlinarith [le_abs_self K₁, abs_nonneg K₂, abs_nonneg K₃]
  · have h := (hK₁ m).2.1
    nlinarith [le_abs_self K₁, abs_nonneg K₂, abs_nonneg K₃]
  · have h := (hK₁ m).2.2.1
    nlinarith [le_abs_self K₁, abs_nonneg K₂, abs_nonneg K₃]
  · have h := (hK₁ m).2.2.2
    nlinarith [le_abs_self K₁, abs_nonneg K₂, abs_nonneg K₃]
  · have h := hK₂ m
    nlinarith [le_abs_self K₂, abs_nonneg K₁, abs_nonneg K₃]
  · have h := hK₃ m
    nlinarith [le_abs_self K₃, abs_nonneg K₁, abs_nonneg K₂]

end GppPrimeSummableWindowSix

#print axioms GppPrimeSummableWindowSix.exists_summable_window_six

namespace GppPrimeRpowBound

theorem exists_rpow_bound {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a ≤ K := by
  have hsumm : Summable fun n : ℕ => 1 / (n : ℝ) ^ a := by
    have h := summable_nat_rpow_inv.2 ha
    simpa [div_eq_mul_inv, Real.rpow_neg (by linarith : (0:ℝ) ≤ a)]
      using h
  refine ⟨∑' n : ℕ, 1 / (n : ℝ) ^ a, fun m => ?_⟩
  exact hsumm.sum_le_tsum _ (fun n _ => by positivity)

end GppPrimeRpowBound

#print axioms GppPrimeRpowBound.exists_rpow_bound

namespace GppPrimeLogSquaredThreeHalfBound

theorem log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < x ^ (1 / 8 : ℝ) by positivity)
  have hlog : Real.log (x ^ (1 / 8 : ℝ)) = Real.log x / 8 := by
    rw [Real.log_rpow hx]
    ring
  rw [hlog] at h
  linarith

theorem exists_log_squared_three_half_bound :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m,
        (Real.log p) ^ 2 / Real.sqrt (p ^ 3) ≤ K := by
  obtain ⟨K, hK⟩ := GppPrimeFiveQuarterBound.exists_five_quarter_bound
  refine ⟨64 * |K|, fun m => ?_⟩
  calc ∑ p ∈ Nat.primesLE m,
        (Real.log p) ^ 2 / Real.sqrt (p ^ 3)
      ≤ ∑ p ∈ Nat.primesLE m,
          64 * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hlognn : 0 ≤ Real.log p := by
          apply Real.log_nonneg
          exact_mod_cast hp2.trans' (by norm_num)
        have hlog := log_le_eight_rpow_eighth hppos
        have heighth : ((p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 =
            (p : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le]
          norm_num
        have hlogsq : (Real.log p) ^ 2 ≤
            64 * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have h := pow_le_pow_left₀ hlognn hlog 2
          rw [mul_pow, heighth] at h
          nlinarith
        have hsqrt : Real.sqrt ((p : ℝ) ^ 3) =
            (p : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul hppos.le]
          norm_num
        rw [show ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) ^ 3 by norm_cast,
          div_le_iff₀ (by positivity :
          (0:ℝ) < Real.sqrt ((p : ℝ) ^ 3)), hsqrt]
        have hmul : (Real.log p) ^ 2 ≤
            64 * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) *
              (p : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
            (0:ℝ) < (p : ℝ) ^ (5 / 4 : ℝ))]
          have h1 : (Real.log p) ^ 2 * (p : ℝ) ^ (5 / 4 : ℝ) ≤
              (64 * (p : ℝ) ^ (1 / 4 : ℝ)) *
                (p : ℝ) ^ (5 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hlogsq (by positivity)
          have h2 : (64 * (p : ℝ) ^ (1 / 4 : ℝ)) *
                (p : ℝ) ^ (5 / 4 : ℝ) =
              64 * (p : ℝ) ^ (3 / 2 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hppos]
            norm_num
          linarith
        exact hmul
    _ = 64 * ∑ p ∈ Nat.primesLE m,
          1 / (p : ℝ) ^ (5 / 4 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 64 * |K| := by
        have h := hK m
        nlinarith [le_abs_self K]

end GppPrimeLogSquaredThreeHalfBound

#print axioms GppPrimeLogSquaredThreeHalfBound.exists_log_squared_three_half_bound

namespace GppLogRpowBound

theorem log_le_inv_mul_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < x ^ ε by positivity)
  have hlog : Real.log (x ^ ε) = ε * Real.log x := by
    rw [Real.log_rpow hx]
  rw [hlog] at h
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  have h3 := (le_div_iff₀ hε).2 (by
    calc Real.log x * ε = ε * Real.log x := by ring
      _ ≤ x ^ ε := h2)
  calc Real.log x ≤ x ^ ε / ε := h3
    _ = ε⁻¹ * x ^ ε := by rw [div_eq_inv_mul, mul_comm]

end GppLogRpowBound

#print axioms GppLogRpowBound.log_le_inv_mul_rpow

namespace GppPrimeLogPowerBound

theorem exists_log_power_bound (k : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / p ^ 2 ≤ K := by
  by_cases hk : k = 0
  · subst hk
    obtain ⟨K, hK⟩ :=
      GppPrimeSquareReciprocalBound.exists_square_reciprocal_bound
    exact ⟨K, fun m => by simpa using hK m⟩
  · have hkpos : (0 : ℝ) < k := by
      exact_mod_cast Nat.pos_of_ne_zero hk
    obtain ⟨K, hK⟩ := GppPrimeRpowBound.exists_rpow_bound
      (a := 3 / 2) (by norm_num)
    refine ⟨(2 * (k : ℝ)) ^ k * |K|, fun m => ?_⟩
    calc ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / p ^ 2
        ≤ ∑ p ∈ Nat.primesLE m,
            (2 * (k : ℝ)) ^ k * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hppos : (0 : ℝ) < p := by
            exact_mod_cast (by omega : 0 < p)
          have hlognn : 0 ≤ Real.log p := by
            apply Real.log_nonneg
            exact_mod_cast hp2.trans' (by norm_num)
          have hε : (0 : ℝ) < (2 * (k : ℝ))⁻¹ := by positivity
          have hlog := GppLogRpowBound.log_le_inv_mul_rpow hppos hε
          rw [inv_inv] at hlog
          have hpow : ((p : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ k =
              (p : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le,
              show (2 * (k : ℝ))⁻¹ * (k : ℝ) = 1 / 2 by
                field_simp]
          have hlogpow : (Real.log p) ^ k ≤
              (2 * (k : ℝ)) ^ k * (p : ℝ) ^ (1 / 2 : ℝ) := by
            have h := pow_le_pow_left₀ hlognn hlog k
            rw [mul_pow, hpow] at h
            exact h
          rw [div_le_iff₀ (by positivity : (0:ℝ) < p ^ 2)]
          have hmul : (Real.log p) ^ k ≤
              (2 * (k : ℝ)) ^ k *
                (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * p ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
              (0:ℝ) < (p : ℝ) ^ (3 / 2 : ℝ))]
            have h1 : (Real.log p) ^ k *
                  (p : ℝ) ^ (3 / 2 : ℝ) ≤
                ((2 * (k : ℝ)) ^ k * (p : ℝ) ^ (1 / 2 : ℝ)) *
                  (p : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hlogpow (by positivity)
            have h2 : ((2 * (k : ℝ)) ^ k *
                  (p : ℝ) ^ (1 / 2 : ℝ)) *
                  (p : ℝ) ^ (3 / 2 : ℝ) =
                (2 * (k : ℝ)) ^ k * p ^ 2 := by
              rw [mul_assoc, ← Real.rpow_add hppos,
                show (1 / 2 + 3 / 2 : ℝ) = 2 by norm_num,
                Real.rpow_two]
            linarith
          exact hmul
      _ = (2 * (k : ℝ)) ^ k * ∑ p ∈ Nat.primesLE m,
            1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * (k : ℝ)) ^ k * |K| := by
          have h := hK m
          have hC : (0 : ℝ) ≤ (2 * (k : ℝ)) ^ k := by positivity
          exact mul_le_mul_of_nonneg_left
            (le_trans h (le_abs_self K)) hC

end GppPrimeLogPowerBound

#print axioms GppPrimeLogPowerBound.exists_log_power_bound

namespace GppPrimeLogPowerThreeHalfBound

theorem exists_log_power_three_half_bound (k : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m,
        (Real.log p) ^ k / Real.sqrt (p ^ 3) ≤ K := by
  by_cases hk : k = 0
  · subst hk
    obtain ⟨K, hK⟩ :=
      GppPrimeThreeHalfBound.exists_three_half_bound
    exact ⟨K, fun m => by simpa using hK m⟩
  · have hkpos : (0 : ℝ) < k := by
      exact_mod_cast Nat.pos_of_ne_zero hk
    obtain ⟨K, hK⟩ :=
      GppPrimeFiveQuarterBound.exists_five_quarter_bound
    refine ⟨(4 * (k : ℝ)) ^ k * |K|, fun m => ?_⟩
    calc ∑ p ∈ Nat.primesLE m,
          (Real.log p) ^ k / Real.sqrt (p ^ 3)
        ≤ ∑ p ∈ Nat.primesLE m,
            (4 * (k : ℝ)) ^ k *
              (1 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hppos : (0 : ℝ) < p := by
            exact_mod_cast (by omega : 0 < p)
          have hlognn : 0 ≤ Real.log p := by
            apply Real.log_nonneg
            exact_mod_cast hp2.trans' (by norm_num)
          have hε : (0 : ℝ) < (4 * (k : ℝ))⁻¹ := by positivity
          have hlog := GppLogRpowBound.log_le_inv_mul_rpow hppos hε
          rw [inv_inv] at hlog
          have hpow : ((p : ℝ) ^ ((4 * (k : ℝ))⁻¹)) ^ k =
              (p : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le,
              show (4 * (k : ℝ))⁻¹ * (k : ℝ) = 1 / 4 by
                field_simp]
          have hlogpow : (Real.log p) ^ k ≤
              (4 * (k : ℝ)) ^ k * (p : ℝ) ^ (1 / 4 : ℝ) := by
            have h := pow_le_pow_left₀ hlognn hlog k
            rw [mul_pow, hpow] at h
            exact h
          have hsqrt : Real.sqrt ((p : ℝ) ^ 3) =
              (p : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul hppos.le]
            norm_num
          rw [show ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) ^ 3 by norm_cast,
            div_le_iff₀ (by positivity :
            (0:ℝ) < Real.sqrt ((p : ℝ) ^ 3)), hsqrt]
          have hmul : (Real.log p) ^ k ≤
              (4 * (k : ℝ)) ^ k *
                (1 / (p : ℝ) ^ (5 / 4 : ℝ)) *
                (p : ℝ) ^ (3 / 2 : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
              (0:ℝ) < (p : ℝ) ^ (5 / 4 : ℝ))]
            have h1 : (Real.log p) ^ k *
                  (p : ℝ) ^ (5 / 4 : ℝ) ≤
                ((4 * (k : ℝ)) ^ k * (p : ℝ) ^ (1 / 4 : ℝ)) *
                  (p : ℝ) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hlogpow (by positivity)
            have h2 : ((4 * (k : ℝ)) ^ k *
                  (p : ℝ) ^ (1 / 4 : ℝ)) *
                  (p : ℝ) ^ (5 / 4 : ℝ) =
                (4 * (k : ℝ)) ^ k * (p : ℝ) ^ (3 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hppos]
              norm_num
            linarith
          exact hmul
      _ = (4 * (k : ℝ)) ^ k * ∑ p ∈ Nat.primesLE m,
            1 / (p : ℝ) ^ (5 / 4 : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 * (k : ℝ)) ^ k * |K| := by
          have h := hK m
          have hC : (0 : ℝ) ≤ (4 * (k : ℝ)) ^ k := by positivity
          exact mul_le_mul_of_nonneg_left
            (le_trans h (le_abs_self K)) hC

end GppPrimeLogPowerThreeHalfBound

#print axioms GppPrimeLogPowerThreeHalfBound.exists_log_power_three_half_bound

namespace GppPrimeLogPowerWindow

theorem exists_log_power_window (k : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ,
      (∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / p ^ 2) ≤ K ∧
      (∑ p ∈ Nat.primesLE m,
        (Real.log p) ^ k / Real.sqrt (p ^ 3)) ≤ K := by
  obtain ⟨K₁, hK₁⟩ :=
    GppPrimeLogPowerBound.exists_log_power_bound k
  obtain ⟨K₂, hK₂⟩ :=
    GppPrimeLogPowerThreeHalfBound.exists_log_power_three_half_bound k
  refine ⟨|K₁| + |K₂|, fun m => ⟨?_, ?_⟩⟩
  · have h := hK₁ m
    nlinarith [le_abs_self K₁, abs_nonneg K₂]
  · have h := hK₂ m
    nlinarith [le_abs_self K₂, abs_nonneg K₁]

end GppPrimeLogPowerWindow

#print axioms GppPrimeLogPowerWindow.exists_log_power_window

namespace GppPrimeLogPowerRpowBound

theorem exists_log_power_rpow_bound (k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, ∀ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a ≤ K := by
  by_cases hk : k = 0
  · subst hk
    obtain ⟨K, hK⟩ := GppPrimeRpowBound.exists_rpow_bound ha
    exact ⟨K, fun m => by simpa using hK m⟩
  · have hkpos : (0 : ℝ) < k := by
      exact_mod_cast Nat.pos_of_ne_zero hk
    have ha1 : (0 : ℝ) < a - 1 := by linarith
    obtain ⟨K, hK⟩ := GppPrimeRpowBound.exists_rpow_bound
      (a := (a + 1) / 2) (by linarith)
    refine ⟨(2 * (k : ℝ) / (a - 1)) ^ k * |K|, fun m => ?_⟩
    calc ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a
        ≤ ∑ p ∈ Nat.primesLE m,
            (2 * (k : ℝ) / (a - 1)) ^ k *
              (1 / (p : ℝ) ^ ((a + 1) / 2)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hppos : (0 : ℝ) < p := by
            exact_mod_cast (by omega : 0 < p)
          have hlognn : 0 ≤ Real.log p := by
            apply Real.log_nonneg
            exact_mod_cast hp2.trans' (by norm_num)
          have hε : (0 : ℝ) < (a - 1) / (2 * (k : ℝ)) := by
            positivity
          have hlog := GppLogRpowBound.log_le_inv_mul_rpow hppos hε
          have hinv : ((a - 1) / (2 * (k : ℝ)))⁻¹ =
              2 * (k : ℝ) / (a - 1) := by
            rw [inv_div]
          rw [hinv] at hlog
          have hpow : ((p : ℝ) ^ ((a - 1) / (2 * (k : ℝ)))) ^ k =
              (p : ℝ) ^ ((a - 1) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hppos.le,
              show (a - 1) / (2 * (k : ℝ)) * (k : ℝ) =
                (a - 1) / 2 by field_simp; ring]
          have hlogpow : (Real.log p) ^ k ≤
              (2 * (k : ℝ) / (a - 1)) ^ k *
                (p : ℝ) ^ ((a - 1) / 2) := by
            have h := pow_le_pow_left₀ hlognn hlog k
            rw [mul_pow, hpow] at h
            exact h
          rw [div_le_iff₀ (by positivity : (0:ℝ) < (p : ℝ) ^ a)]
          have hmul : (Real.log p) ^ k ≤
              (2 * (k : ℝ) / (a - 1)) ^ k *
                (1 / (p : ℝ) ^ ((a + 1) / 2)) *
                (p : ℝ) ^ a := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity :
              (0:ℝ) < (p : ℝ) ^ ((a + 1) / 2))]
            have h1 : (Real.log p) ^ k *
                  (p : ℝ) ^ ((a + 1) / 2) ≤
                ((2 * (k : ℝ) / (a - 1)) ^ k *
                  (p : ℝ) ^ ((a - 1) / 2)) *
                  (p : ℝ) ^ ((a + 1) / 2) :=
              mul_le_mul_of_nonneg_right hlogpow (by positivity)
            have h2 : ((2 * (k : ℝ) / (a - 1)) ^ k *
                  (p : ℝ) ^ ((a - 1) / 2)) *
                  (p : ℝ) ^ ((a + 1) / 2) =
                (2 * (k : ℝ) / (a - 1)) ^ k * (p : ℝ) ^ a := by
              rw [mul_assoc, ← Real.rpow_add hppos,
                show (a - 1) / 2 + (a + 1) / 2 = a by ring]
            linarith
          exact hmul
      _ = (2 * (k : ℝ) / (a - 1)) ^ k *
            ∑ p ∈ Nat.primesLE m,
              1 / (p : ℝ) ^ ((a + 1) / 2) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * (k : ℝ) / (a - 1)) ^ k * |K| := by
          have h := hK m
          have hC : (0 : ℝ) ≤ (2 * (k : ℝ) / (a - 1)) ^ k := by
            positivity
          exact mul_le_mul_of_nonneg_left
            (le_trans h (le_abs_self K)) hC

end GppPrimeLogPowerRpowBound

#print axioms GppPrimeLogPowerRpowBound.exists_log_power_rpow_bound

namespace GppPrimeZetaTendsto

theorem exists_prime_zeta_tendsto {a : ℝ} (ha : 1 < a) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun m : ℕ => ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
        Filter.atTop (nhds L) ∧
      ∀ m : ℕ,
        (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) ≤ L := by
  obtain ⟨K, hK⟩ := GppPrimeRpowBound.exists_rpow_bound ha
  have hmono : Monotone
      (fun m : ℕ => ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) := by
    intro m n hmn
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono hmn)
    intro p _ _
    positivity
  have hbdd : BddAbove (Set.range
      (fun m : ℕ => ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hK m
  refine ⟨⨆ m : ℕ, ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a,
    tendsto_atTop_ciSup hmono hbdd, fun m => ?_⟩
  exact le_ciSup hbdd m

end GppPrimeZetaTendsto

#print axioms GppPrimeZetaTendsto.exists_prime_zeta_tendsto

namespace GppPrimeLogPowerZetaTendsto

theorem exists_log_power_zeta_tendsto (k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun m : ℕ =>
          ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a)
        Filter.atTop (nhds L) ∧
      ∀ m : ℕ,
        (∑ p ∈ Nat.primesLE m,
          (Real.log p) ^ k / (p : ℝ) ^ a) ≤ L := by
  obtain ⟨K, hK⟩ :=
    GppPrimeLogPowerRpowBound.exists_log_power_rpow_bound k ha
  have hmono : Monotone
      (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a) := by
    intro m n hmn
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono hmn)
    intro p hp _
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hlognn : 0 ≤ Real.log p := by
      apply Real.log_nonneg
      exact_mod_cast hp2.trans' (by norm_num)
    exact div_nonneg (pow_nonneg hlognn k) (by positivity)
  have hbdd : BddAbove (Set.range
      (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a)) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hK m
  refine ⟨⨆ m : ℕ,
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a,
    tendsto_atTop_ciSup hmono hbdd, fun m => ?_⟩
  exact le_ciSup hbdd m

end GppPrimeLogPowerZetaTendsto

#print axioms GppPrimeLogPowerZetaTendsto.exists_log_power_zeta_tendsto

namespace GppPrimeZetaTail

theorem exists_prime_zeta_tail {a : ℝ} (ha : 1 < a) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun m : ℕ => ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
        Filter.atTop (nhds L) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        L - (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) < ε := by
  obtain ⟨L, hL, hle⟩ :=
    GppPrimeZetaTendsto.exists_prime_zeta_tendsto ha
  refine ⟨L, hL, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hL ε hε
  refine ⟨M, fun m hm => ?_⟩
  have hdist := hM m hm
  rw [Real.dist_eq] at hdist
  have h1 := abs_lt.1 hdist
  linarith [hle m]

end GppPrimeZetaTail

#print axioms GppPrimeZetaTail.exists_prime_zeta_tail

namespace GppPrimeZetaInterval

theorem prime_zeta_interval_small {a : ℝ} (ha : 1 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (∑ p ∈ Nat.primesLE n \ Nat.primesLE m,
        1 / (p : ℝ) ^ a) < ε := by
  obtain ⟨L, hL, _htail⟩ :=
    GppPrimeZetaTail.exists_prime_zeta_tail ha
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (by linarith)
  refine ⟨M, fun m n hm hmn => ?_⟩
  have hsplit := Finset.sum_sdiff
    (Nat.primesLE_mono hmn)
    (f := fun p : ℕ => 1 / (p : ℝ) ^ a)
  have hdistm := hM m hm
  have hdistn := hM n (hm.trans hmn)
  rw [Real.dist_eq] at hdistm hdistn
  have h1 := abs_lt.1 hdistm
  have h2 := abs_lt.1 hdistn
  linarith

end GppPrimeZetaInterval

#print axioms GppPrimeZetaInterval.prime_zeta_interval_small

namespace GppPrimeZetaDiverges

open Filter Topology

theorem prime_zeta_diverges {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (f₁ := fun m : ℕ => ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p)
  · filter_upwards with m
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast hp2.trans' (by norm_num)
    have hpa : (p : ℝ) ^ a ≤ p := by
      have h := Real.rpow_le_rpow_of_exponent_le hp1 ha
      rwa [Real.rpow_one] at h
    have hpapos : (0 : ℝ) < (p : ℝ) ^ a := by positivity
    exact one_div_le_one_div_of_le hpapos hpa
  · exact GppPrimeReciprocalTendsto.prime_reciprocal_tendsto_atTop

end GppPrimeZetaDiverges

#print axioms GppPrimeZetaDiverges.prime_zeta_diverges

namespace GppPrimeZetaThreshold

open Filter Topology

theorem prime_zeta_threshold (a : ℝ) :
    (1 < a → ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
        atTop (nhds L) ∧
      ∀ m : ℕ,
        (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) ≤ L) ∧
    (a ≤ 1 → Tendsto (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
        atTop atTop) :=
  ⟨fun ha => GppPrimeZetaTendsto.exists_prime_zeta_tendsto ha,
    fun ha => GppPrimeZetaDiverges.prime_zeta_diverges ha⟩

end GppPrimeZetaThreshold

#print axioms GppPrimeZetaThreshold.prime_zeta_threshold

namespace GppPrimeLogPowerDiverges

open Filter Topology

theorem log_power_diverges (k : ℕ) {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun m : ℕ =>
      ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a)
      atTop atTop := by
  have hlog2 : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  apply tendsto_atTop_mono' atTop
    (f₁ := fun m : ℕ =>
      (Real.log 2) ^ k *
        ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p)
  · filter_upwards with m
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast hp2.trans' (by norm_num)
    have hlogle : Real.log 2 ≤ Real.log p := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hp2
    have hpa : (p : ℝ) ^ a ≤ p := by
      have h := Real.rpow_le_rpow_of_exponent_le hp1 ha
      rwa [Real.rpow_one] at h
    have hpapos : (0 : ℝ) < (p : ℝ) ^ a := by positivity
    have hrec : (1 : ℝ) / p ≤ 1 / (p : ℝ) ^ a :=
      one_div_le_one_div_of_le hpapos hpa
    have hpow : (Real.log 2) ^ k ≤ (Real.log p) ^ k :=
      pow_le_pow_left₀ hlog2.le hlogle k
    calc (Real.log 2) ^ k * ((1 : ℝ) / p)
        ≤ (Real.log p) ^ k * (1 / (p : ℝ) ^ a) :=
          mul_le_mul hpow hrec (by positivity)
            (pow_nonneg hlog2.le k)
      _ = (Real.log p) ^ k / (p : ℝ) ^ a := by ring
  · exact Filter.Tendsto.const_mul_atTop
      (pow_pos hlog2 k)
      GppPrimeReciprocalTendsto.prime_reciprocal_tendsto_atTop

end GppPrimeLogPowerDiverges

#print axioms GppPrimeLogPowerDiverges.log_power_diverges

namespace GppPrimeLogPowerThreshold

open Filter Topology

theorem log_power_threshold (k : ℕ) (a : ℝ) :
    (1 < a → ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a)
        atTop (nhds L) ∧
      ∀ m : ℕ,
        (∑ p ∈ Nat.primesLE m,
          (Real.log p) ^ k / (p : ℝ) ^ a) ≤ L) ∧
    (a ≤ 1 → Tendsto (fun m : ℕ =>
        ∑ p ∈ Nat.primesLE m, (Real.log p) ^ k / (p : ℝ) ^ a)
        atTop atTop) :=
  ⟨fun ha =>
      GppPrimeLogPowerZetaTendsto.exists_log_power_zeta_tendsto k ha,
    fun ha => GppPrimeLogPowerDiverges.log_power_diverges k ha⟩

end GppPrimeLogPowerThreshold

#print axioms GppPrimeLogPowerThreshold.log_power_threshold

namespace GppEulerProductBound

theorem exists_euler_product_bound {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, ∀ m : ℕ,
      ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹ ≤ K := by
  obtain ⟨K, hK⟩ := GppPrimeRpowBound.exists_rpow_bound ha
  refine ⟨Real.exp (2 * |K|), fun m => ?_⟩
  calc ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹
      ≤ ∏ p ∈ Nat.primesLE m, Real.exp (2 / (p : ℝ) ^ a) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hpa : (2 : ℝ) ≤ (p : ℝ) ^ a := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ ≤ (2 : ℝ) ^ a :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.le
              _ ≤ (p : ℝ) ^ a :=
                  Real.rpow_le_rpow (by norm_num)
                    (by exact_mod_cast hp2) (by linarith)
          have hx : 1 / (p : ℝ) ^ a ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hpa
          exact inv_nonneg.mpr (by linarith)
        · intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hpa : (2 : ℝ) ≤ (p : ℝ) ^ a := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ ≤ (2 : ℝ) ^ a :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.le
              _ ≤ (p : ℝ) ^ a :=
                  Real.rpow_le_rpow (by norm_num)
                    (by exact_mod_cast hp2) (by linarith)
          have hx0 : (0 : ℝ) < 1 / (p : ℝ) ^ a := by positivity
          have hx : 1 / (p : ℝ) ^ a ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hpa
          rw [show (2 : ℝ) / (p : ℝ) ^ a =
              2 * (1 / (p : ℝ) ^ a) by ring,
            inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have hexp := Real.add_one_le_exp (2 * (1 / (p : ℝ) ^ a))
          have hmul := mul_le_mul_of_nonneg_right hexp
            (show (0 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ a by linarith)
          nlinarith
    _ = Real.exp (∑ p ∈ Nat.primesLE m, 2 / (p : ℝ) ^ a) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
    _ ≤ Real.exp (2 * |K|) := by
        apply Real.exp_le_exp.mpr
        have h := hK m
        linarith [le_abs_self K]

end GppEulerProductBound

#print axioms GppEulerProductBound.exists_euler_product_bound

namespace GppEulerProductTendsto

open Filter Topology

theorem exists_euler_product_tendsto {a : ℝ} (ha : 1 < a) :
    ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)
        atTop (nhds L) ∧
      ∀ m : ℕ,
        (∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹) ≤ L := by
  obtain ⟨K, hK⟩ :=
    GppEulerProductBound.exists_euler_product_bound ha
  have hmono : Monotone (fun m : ℕ =>
      ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹) := by
    intro m n hmn
    apply Finset.prod_le_prod_of_subset_of_one_le'
      (Nat.primesLE_mono hmn)
    intro p hp _
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hpa : (2 : ℝ) ≤ (p : ℝ) ^ a := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ ≤ (2 : ℝ) ^ a :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.le
        _ ≤ (p : ℝ) ^ a :=
            Real.rpow_le_rpow (by norm_num)
              (by exact_mod_cast hp2) (by linarith)
    have hx0 : (0 : ℝ) < 1 / (p : ℝ) ^ a := by positivity
    have hx : 1 / (p : ℝ) ^ a ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpa
    have h1 : (1 : ℝ) ≤ 1 / (1 - 1 / (p : ℝ) ^ a) :=
      (one_le_div (by linarith)).mpr (by linarith)
    simpa [one_div] using h1
  have hbdd : BddAbove (Set.range (fun m : ℕ =>
      ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hK m
  refine ⟨⨆ m : ℕ,
      ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹,
    tendsto_atTop_ciSup hmono hbdd, fun m => ?_⟩
  exact le_ciSup hbdd m

end GppEulerProductTendsto

#print axioms GppEulerProductTendsto.exists_euler_product_tendsto

namespace GppEulerProductDiverges

open Filter Topology

theorem euler_product_diverges {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1) :
    Tendsto (fun m : ℕ =>
      ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (f₁ := fun m : ℕ =>
      Real.exp (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a))
  · filter_upwards with m
    have hfactor : ∀ p ∈ Nat.primesLE m,
        (0 : ℝ) < 1 - 1 / (p : ℝ) ^ a := by
      intro p hp
      have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hpa : (1 : ℝ) < (p : ℝ) ^ a := by
        have h := Real.rpow_lt_rpow_of_exponent_lt
          (show (1 : ℝ) < p by exact_mod_cast hp2.trans' (by norm_num))
          ha0
        rwa [Real.rpow_zero] at h
      have hx : 1 / (p : ℝ) ^ a < 1 :=
        (div_lt_one (by positivity)).mpr hpa
      linarith
    have hprodpos : (0 : ℝ) <
        ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹ :=
      Finset.prod_pos (fun p hp => inv_pos.mpr (hfactor p hp))
    have hlog : (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a) ≤
        Real.log (∏ p ∈ Nat.primesLE m,
          (1 - 1 / (p : ℝ) ^ a)⁻¹) := by
      rw [Real.log_prod _ _ (fun p hp =>
        ne_of_gt (inv_pos.mpr (hfactor p hp)))]
      apply Finset.sum_le_sum
      intro p hp
      rw [Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (hfactor p hp)
      linarith
    calc Real.exp (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ a)
        ≤ Real.exp (Real.log
            (∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)) :=
          Real.exp_le_exp.mpr hlog
      _ = ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹ :=
          Real.exp_log hprodpos
  · exact Real.tendsto_exp_atTop.comp
      (GppPrimeZetaDiverges.prime_zeta_diverges ha)

end GppEulerProductDiverges

#print axioms GppEulerProductDiverges.euler_product_diverges

namespace GppEulerProductThreshold

open Filter Topology

theorem euler_product_threshold {a : ℝ} (ha0 : 0 < a) :
    (1 < a → ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)
        atTop (nhds L) ∧
      ∀ m : ℕ,
        (∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹) ≤ L) ∧
    (a ≤ 1 → Tendsto (fun m : ℕ =>
        ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ a)⁻¹)
        atTop atTop) :=
  ⟨fun ha =>
      GppEulerProductTendsto.exists_euler_product_tendsto ha,
    fun ha =>
      GppEulerProductDiverges.euler_product_diverges ha0 ha⟩

end GppEulerProductThreshold

#print axioms GppEulerProductThreshold.euler_product_threshold

namespace GppEulerLogTendsto

open Filter Topology

theorem exists_euler_log_tendsto {a : ℝ} (ha : 1 < a) :
    ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        Real.log (∏ p ∈ Nat.primesLE m,
          (1 - 1 / (p : ℝ) ^ a)⁻¹))
        atTop (nhds L) := by
  obtain ⟨L, hL, hle⟩ :=
    GppEulerProductTendsto.exists_euler_product_tendsto ha
  have hLpos : (0 : ℝ) < L := by
    have h2 := hle 2
    have hprod : (1 : ℝ) ≤
        ∏ p ∈ Nat.primesLE 2, (1 - 1 / (p : ℝ) ^ a)⁻¹ := by
      apply Finset.one_le_prod'
      intro p hp
      have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hpa : (2 : ℝ) ≤ (p : ℝ) ^ a := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ ≤ (2 : ℝ) ^ a :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.le
          _ ≤ (p : ℝ) ^ a :=
              Real.rpow_le_rpow (by norm_num)
                (by exact_mod_cast hp2) (by linarith)
      have hx0 : (0 : ℝ) < 1 / (p : ℝ) ^ a := by positivity
      have hx : 1 / (p : ℝ) ^ a ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hpa
      have h1 : (1 : ℝ) ≤ 1 / (1 - 1 / (p : ℝ) ^ a) :=
        (one_le_div (by linarith)).mpr (by linarith)
      simpa [one_div] using h1
    linarith
  exact ⟨Real.log L,
    (Real.continuousAt_log hLpos.ne').tendsto.comp hL⟩

end GppEulerLogTendsto

#print axioms GppEulerLogTendsto.exists_euler_log_tendsto

namespace GppEulerLogDiverges

open Filter Topology

theorem euler_log_diverges {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1) :
    Tendsto (fun m : ℕ =>
      Real.log (∏ p ∈ Nat.primesLE m,
        (1 - 1 / (p : ℝ) ^ a)⁻¹))
      atTop atTop :=
  Real.tendsto_log_atTop.comp
    (GppEulerProductDiverges.euler_product_diverges ha0 ha)

end GppEulerLogDiverges

#print axioms GppEulerLogDiverges.euler_log_diverges

namespace GppEulerLogThreshold

open Filter Topology

theorem euler_log_threshold {a : ℝ} (ha0 : 0 < a) :
    (1 < a → ∃ L : ℝ,
      Tendsto (fun m : ℕ =>
        Real.log (∏ p ∈ Nat.primesLE m,
          (1 - 1 / (p : ℝ) ^ a)⁻¹))
        atTop (nhds L)) ∧
    (a ≤ 1 → Tendsto (fun m : ℕ =>
        Real.log (∏ p ∈ Nat.primesLE m,
          (1 - 1 / (p : ℝ) ^ a)⁻¹))
        atTop atTop) :=
  ⟨fun ha => GppEulerLogTendsto.exists_euler_log_tendsto ha,
    fun ha => GppEulerLogDiverges.euler_log_diverges ha0 ha⟩

end GppEulerLogThreshold

#print axioms GppEulerLogThreshold.euler_log_threshold

namespace GppPrimeSquareExplicit

theorem sum_range_telescope (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 : ℝ) / ((n + 2) * (n + 1)) =
      1 - 1 / (m + 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring

theorem prime_square_sum_le_one (m : ℕ) :
    ∑ p ∈ Nat.primesLE m, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  calc ∑ p ∈ Nat.primesLE m, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Nat.primesLE m,
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          positivity
        apply one_div_le_one_div_of_le hpos
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith
    _ ≤ ∑ n ∈ Finset.Icc 2 m,
          (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hpm : p ≤ m := Nat.le_of_mem_primesLE hp
          exact Finset.mem_Icc.mpr ⟨hp2, hpm⟩
        · intro n hn _
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          positivity
    _ = ∑ n ∈ Finset.range (m + 1 - 2),
          (1 : ℝ) / (((2 + n : ℕ) : ℝ) * (((2 + n : ℕ) : ℝ) - 1)) :=
        Finset.sum_Icc_eq_sum_range _ _ _
    _ = ∑ n ∈ Finset.range (m + 1 - 2),
          (1 : ℝ) / ((n + 2) * (n + 1)) := by
        apply Finset.sum_congr rfl
        intro n _
        push_cast
        ring_nf
    _ = 1 - 1 / ((m + 1 - 2 : ℕ) + 1 : ℝ) :=
        sum_range_telescope _
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((m + 1 - 2 : ℕ) + 1 : ℝ) := by
          positivity
        linarith

end GppPrimeSquareExplicit

#print axioms GppPrimeSquareExplicit.prime_square_sum_le_one

namespace GppEulerSquareExplicit

theorem euler_square_product_le_exp_two (m : ℕ) :
    ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ 2)⁻¹ ≤
      Real.exp 2 := by
  calc ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ) ^ 2)⁻¹
      ≤ ∏ p ∈ Nat.primesLE m, Real.exp (2 / (p : ℝ) ^ 2) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hx : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := by
            apply one_div_le_one_div_of_le (by norm_num)
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
            nlinarith
          exact inv_nonneg.mpr (by linarith)
        · intro p hp
          have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
          have hx0 : (0 : ℝ) < 1 / (p : ℝ) ^ 2 := by positivity
          have hx : 1 / (p : ℝ) ^ 2 ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num)
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
            nlinarith
          rw [show (2 : ℝ) / (p : ℝ) ^ 2 =
              2 * (1 / (p : ℝ) ^ 2) by ring,
            inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have hexp := Real.add_one_le_exp (2 * (1 / (p : ℝ) ^ 2))
          have hmul := mul_le_mul_of_nonneg_right hexp
            (show (0 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 by linarith)
          nlinarith
    _ = Real.exp (∑ p ∈ Nat.primesLE m, 2 / (p : ℝ) ^ 2) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * ∑ p ∈ Nat.primesLE m, 1 / (p : ℝ) ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
    _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.mpr
        have h := GppPrimeSquareExplicit.prime_square_sum_le_one m
        linarith

end GppEulerSquareExplicit

#print axioms GppEulerSquareExplicit.euler_square_product_le_exp_two

namespace GppBertrandIntervalReciprocal

theorem interval_reciprocal_ge {m : ℕ} (hm : m ≠ 0) :
    (1 : ℝ) / (2 * m) ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m, (1 : ℝ) / p := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m hm
  have hpmem : p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m := by
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hp2m, hpprime⟩, fun h => by omega⟩
  calc (1 : ℝ) / (2 * m) ≤ 1 / (p : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (p : ℝ) ≤ 2 * m := by
          have h : (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
            exact_mod_cast hp2m
          push_cast at h
          linarith
        linarith
    _ ≤ ∑ q ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
          (1 : ℝ) / q :=
        Finset.single_le_sum
          (fun q _ => by positivity) hpmem

end GppBertrandIntervalReciprocal

#print axioms GppBertrandIntervalReciprocal.interval_reciprocal_ge

namespace GppBertrandIntervalMertens

theorem interval_mertens_ge {m : ℕ} (hm : 2 ≤ m) :
    Real.log m / (2 * m) ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
        Real.log p / p := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hpmem : p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m := by
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hp2m, hpprime⟩, fun h => by omega⟩
  have hlogm : (0 : ℝ) ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast hm.trans' (by norm_num))
  have hlogle : Real.log m ≤ Real.log p := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpm.le
  have hrec : (1 : ℝ) / (2 * m) ≤ 1 / (p : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h : (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast hp2m
    push_cast at h
    linarith
  calc Real.log m / (2 * m)
      = Real.log m * (1 / (2 * (m : ℝ))) := by ring
    _ ≤ Real.log p * (1 / (p : ℝ)) :=
        mul_le_mul hlogle hrec (by positivity) hlogm
    _ = Real.log p / p := by ring
    _ ≤ ∑ q ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
          Real.log q / q := by
        apply Finset.single_le_sum _ hpmem
        intro q hq
        have hq2 : 2 ≤ q :=
          Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
        have hlogq : (0 : ℝ) ≤ Real.log q :=
          Real.log_nonneg (by exact_mod_cast hq2.trans' (by norm_num))
        exact div_nonneg hlogq (by positivity)

end GppBertrandIntervalMertens

#print axioms GppBertrandIntervalMertens.interval_mertens_ge

namespace GppBertrandIntervalTheta

theorem interval_theta_ge {m : ℕ} (hm : 2 ≤ m) :
    Real.log m ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
        Real.log p := by
  obtain ⟨p, hpprime, hpm, hp2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hpmem : p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m := by
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hp2m, hpprime⟩, fun h => by omega⟩
  calc Real.log m ≤ Real.log p := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpm.le
    _ ≤ ∑ q ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
          Real.log q := by
        apply Finset.single_le_sum _ hpmem
        intro q hq
        have hq2 : 2 ≤ q :=
          Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
        exact Real.log_nonneg
          (by exact_mod_cast hq2.trans' (by norm_num))

end GppBertrandIntervalTheta

#print axioms GppBertrandIntervalTheta.interval_theta_ge

namespace GppBertrandIntervalWindow

theorem interval_window {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (2 * m) ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m, (1 : ℝ) / p ∧
    Real.log m / (2 * m) ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
        Real.log p / p ∧
    Real.log m ≤
      ∑ p ∈ Nat.primesLE (2 * m) \ Nat.primesLE m,
        Real.log p :=
  ⟨GppBertrandIntervalReciprocal.interval_reciprocal_ge (by omega),
    GppBertrandIntervalMertens.interval_mertens_ge hm,
    GppBertrandIntervalTheta.interval_theta_ge hm⟩

end GppBertrandIntervalWindow

#print axioms GppBertrandIntervalWindow.interval_window

namespace GppDyadicReciprocalLower

theorem dyadic_reciprocal_lower (k : ℕ) :
    1 - 1 / (2 : ℝ) ^ k ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), (1 : ℝ) / p := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit :
          ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), (1 : ℝ) / p =
            (∑ p ∈ Nat.primesLE (2 ^ k), (1 : ℝ) / p) +
              ∑ p ∈ Nat.primesLE (2 ^ (k + 1)) \
                  Nat.primesLE (2 ^ k), (1 : ℝ) / p := by
        rw [← Finset.sum_sdiff]
        apply Nat.primesLE_mono
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hinterval :
          (1 : ℝ) / (2 * 2 ^ k) ≤
            ∑ p ∈ Nat.primesLE (2 * 2 ^ k) \
                Nat.primesLE (2 ^ k), (1 : ℝ) / p :=
        GppBertrandIntervalReciprocal.interval_reciprocal_ge
          (by positivity)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hsplit, hpow] at *
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hcast : ((2 * 2 ^ k : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
        push_cast
        ring
      rw [hcast] at hinterval
      have hgoal : (1 : ℝ) - 1 / (2 : ℝ) ^ (k + 1) =
          (1 - 1 / (2 : ℝ) ^ k) + 1 / (2 * (2 : ℝ) ^ k) := by
        field_simp
        ring
      rw [hgoal]
      exact add_le_add ih hinterval

end GppDyadicReciprocalLower

#print axioms GppDyadicReciprocalLower.dyadic_reciprocal_lower

namespace GppDyadicThetaLower

theorem dyadic_theta_lower (k : ℕ) :
    (k : ℝ) * (k - 1) / 2 * Real.log 2 ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [Nat.primesLE]
        exact Real.log_nonneg (by norm_num)
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hsplit :
            ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p =
              (∑ p ∈ Nat.primesLE (2 ^ k), Real.log p) +
                ∑ p ∈ Nat.primesLE (2 ^ (k + 1)) \
                    Nat.primesLE (2 ^ k), Real.log p := by
          rw [← Finset.sum_sdiff]
          apply Nat.primesLE_mono
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hinterval :
            Real.log (2 ^ k : ℕ) ≤
              ∑ p ∈ Nat.primesLE (2 * 2 ^ k) \
                  Nat.primesLE (2 ^ k), Real.log p :=
          GppBertrandIntervalTheta.interval_theta_ge (by
            calc (2 : ℕ) = 2 ^ 1 := rfl
              _ ≤ 2 ^ k :=
                  Nat.pow_le_pow_right (by norm_num) hk1)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        rw [hsplit, hpow]
        have hlog : Real.log ((2 ^ k : ℕ) : ℝ) =
            k * Real.log 2 := by
          push_cast
          rw [Real.log_pow]
        rw [hlog] at hinterval
        have hgoal : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) / 2 *
              Real.log 2 =
            (k : ℝ) * (k - 1) / 2 * Real.log 2 +
              k * Real.log 2 := by
          push_cast
          ring
        rw [hgoal]
        exact add_le_add ih hinterval

end GppDyadicThetaLower

#print axioms GppDyadicThetaLower.dyadic_theta_lower

namespace GppDyadicMertensLower

theorem dyadic_mertens_lower (k : ℕ) :
    Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k) ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / p := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [Nat.primesLE]
        positivity
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hsplit :
            ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p / p =
              (∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / p) +
                ∑ p ∈ Nat.primesLE (2 ^ (k + 1)) \
                    Nat.primesLE (2 ^ k), Real.log p / p := by
          rw [← Finset.sum_sdiff]
          apply Nat.primesLE_mono
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hinterval :
            Real.log (2 ^ k : ℕ) / (2 * 2 ^ k) ≤
              ∑ p ∈ Nat.primesLE (2 * 2 ^ k) \
                  Nat.primesLE (2 ^ k), Real.log p / p :=
          GppBertrandIntervalMertens.interval_mertens_ge (by
            calc (2 : ℕ) = 2 ^ 1 := rfl
              _ ≤ 2 ^ k :=
                  Nat.pow_le_pow_right (by norm_num) hk1)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        rw [hsplit, hpow]
        have hlog : Real.log ((2 ^ k : ℕ) : ℝ) =
            k * Real.log 2 := by
          push_cast
          rw [Real.log_pow]
        have hcast : ((2 * 2 ^ k : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
          push_cast
          ring
        rw [hlog, hcast] at hinterval
        have hgoal : Real.log 2 *
              (1 - ((k + 1 : ℕ) + 1 : ℝ) / 2 ^ (k + 1)) =
            Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k) +
              k * Real.log 2 / (2 * (2 : ℝ) ^ k) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          field_simp
          ring
        rw [hgoal]
        exact add_le_add ih hinterval

end GppDyadicMertensLower

#print axioms GppDyadicMertensLower.dyadic_mertens_lower

namespace GppDyadicWindow

theorem dyadic_window (k : ℕ) :
    1 - 1 / (2 : ℝ) ^ k ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), (1 : ℝ) / p ∧
    (k : ℝ) * (k - 1) / 2 * Real.log 2 ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p ∧
    Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k) ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / p :=
  ⟨GppDyadicReciprocalLower.dyadic_reciprocal_lower k,
    GppDyadicThetaLower.dyadic_theta_lower k,
    GppDyadicMertensLower.dyadic_mertens_lower k⟩

end GppDyadicWindow

#print axioms GppDyadicWindow.dyadic_window

namespace GppDyadicSlopeLower

theorem dyadic_slope_lower (k : ℕ) :
    4 * Real.log 2 *
        (Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k)) ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), 4 * (Real.log p) ^ 2 / p := by
  have hterm : ∀ p ∈ Nat.primesLE (2 ^ k),
      4 * Real.log 2 * (Real.log p / p) ≤
        4 * (Real.log p) ^ 2 / p := by
    intro p hp
    have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
    have hlog2 : Real.log 2 ≤ Real.log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
    have hlogp : (0 : ℝ) ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast hp2.trans' (by norm_num))
    rw [show 4 * Real.log 2 * (Real.log p / (p : ℝ)) =
        (4 * Real.log 2 * Real.log p) / p by ring,
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < p)]
    nlinarith
  calc 4 * Real.log 2 *
          (Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k))
      ≤ 4 * Real.log 2 *
          ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / p := by
        apply mul_le_mul_of_nonneg_left
          (GppDyadicMertensLower.dyadic_mertens_lower k)
        have : (0 : ℝ) ≤ Real.log 2 :=
          Real.log_nonneg (by norm_num)
        positivity
    _ = ∑ p ∈ Nat.primesLE (2 ^ k),
          4 * Real.log 2 * (Real.log p / p) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ Nat.primesLE (2 ^ k),
          4 * (Real.log p) ^ 2 / p :=
        Finset.sum_le_sum hterm

end GppDyadicSlopeLower

#print axioms GppDyadicSlopeLower.dyadic_slope_lower

namespace GppDyadicLambdaLower

open ArithmeticFunction

theorem dyadic_lambda_lower (k : ℕ) :
    (k : ℝ) * (k - 1) / 2 * Real.log 2 ≤
      ∑ d ∈ Finset.Ioc 0 (2 ^ k), Λ d := by
  rw [GppLambdaFinset.psi_eq_theta_add_prime_pow_filter,
    Chebyshev.theta_eq_sum_primesLE_log]
  have hnonneg : (0 : ℝ) ≤
      ∑ d ∈ (Finset.Ioc 0 (2 ^ k)).filter
          (fun d => IsPrimePow d ∧ ¬ d.Prime), Λ d :=
    Finset.sum_nonneg (fun d _ =>
      ArithmeticFunction.vonMangoldt_nonneg)
  have htheta := GppDyadicThetaLower.dyadic_theta_lower k
  linarith

end GppDyadicLambdaLower

#print axioms GppDyadicLambdaLower.dyadic_lambda_lower

namespace GppDyadicWindowFive

open ArithmeticFunction

theorem dyadic_window_five (k : ℕ) :
    1 - 1 / (2 : ℝ) ^ k ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), (1 : ℝ) / p ∧
    (k : ℝ) * (k - 1) / 2 * Real.log 2 ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p ∧
    Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k) ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / p ∧
    4 * Real.log 2 *
        (Real.log 2 * (1 - (k + 1 : ℝ) / 2 ^ k)) ≤
      ∑ p ∈ Nat.primesLE (2 ^ k), 4 * (Real.log p) ^ 2 / p ∧
    (k : ℝ) * (k - 1) / 2 * Real.log 2 ≤
      ∑ d ∈ Finset.Ioc 0 (2 ^ k), Λ d :=
  ⟨GppDyadicReciprocalLower.dyadic_reciprocal_lower k,
    GppDyadicThetaLower.dyadic_theta_lower k,
    GppDyadicMertensLower.dyadic_mertens_lower k,
    GppDyadicSlopeLower.dyadic_slope_lower k,
    GppDyadicLambdaLower.dyadic_lambda_lower k⟩

end GppDyadicWindowFive

#print axioms GppDyadicWindowFive.dyadic_window_five

namespace GppPrimeCountExplicit

theorem prime_count_le (m : ℕ) :
    (Nat.primesLE m).card ≤ m := by
  calc (Nat.primesLE m).card
      ≤ (Finset.Icc 2 m).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_Icc.mpr
          ⟨Nat.two_le_of_mem_primesLE hp,
            Nat.le_of_mem_primesLE hp⟩
    _ ≤ m := by
        rw [Nat.card_Icc]
        omega

end GppPrimeCountExplicit

#print axioms GppPrimeCountExplicit.prime_count_le

namespace GppThetaExplicitUpper

theorem theta_le_card_mul_log {m : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ Nat.primesLE m, Real.log p ≤
      m * Real.log m := by
  have hlogm : (0 : ℝ) ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast hm.trans' (by norm_num))
  calc ∑ p ∈ Nat.primesLE m, Real.log p
      ≤ ∑ _p ∈ Nat.primesLE m, Real.log m := by
        apply Finset.sum_le_sum
        intro p hp
        exact Real.log_le_log
          (by exact_mod_cast
            (Nat.two_le_of_mem_primesLE hp).trans' (by norm_num))
          (by exact_mod_cast Nat.le_of_mem_primesLE hp)
    _ = (Nat.primesLE m).card * Real.log m := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * Real.log m := by
        apply mul_le_mul_of_nonneg_right _ hlogm
        exact_mod_cast GppPrimeCountExplicit.prime_count_le m

end GppThetaExplicitUpper

#print axioms GppThetaExplicitUpper.theta_le_card_mul_log

namespace GppLambdaExplicitUpper

open ArithmeticFunction

theorem lambda_sum_le (m : ℕ) :
    ∑ d ∈ Finset.Ioc 0 m, Λ d ≤ m * Real.log m := by
  calc ∑ d ∈ Finset.Ioc 0 m, Λ d
      ≤ ∑ _d ∈ Finset.Ioc 0 m, Real.log m := by
        apply Finset.sum_le_sum
        intro d hd
        exact (ArithmeticFunction.vonMangoldt_le_log).trans
          (Real.log_le_log
            (by exact_mod_cast (Finset.mem_Ioc.mp hd).1)
            (by exact_mod_cast (Finset.mem_Ioc.mp hd).2))
    _ = m * Real.log m := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        simp

end GppLambdaExplicitUpper

#print axioms GppLambdaExplicitUpper.lambda_sum_le

namespace GppExplicitUpperWindow

open ArithmeticFunction

theorem explicit_upper_window {m : ℕ} (hm : 2 ≤ m) :
    (Nat.primesLE m).card ≤ m ∧
    ∑ p ∈ Nat.primesLE m, Real.log p ≤ m * Real.log m ∧
    ∑ d ∈ Finset.Ioc 0 m, Λ d ≤ m * Real.log m :=
  ⟨GppPrimeCountExplicit.prime_count_le m,
    GppThetaExplicitUpper.theta_le_card_mul_log hm,
    GppLambdaExplicitUpper.lambda_sum_le m⟩

end GppExplicitUpperWindow

#print axioms GppExplicitUpperWindow.explicit_upper_window

namespace GppReciprocalExplicitUpper

theorem reciprocal_sum_le (m : ℕ) :
    ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ≤ m / 2 := by
  calc ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p
      ≤ ∑ _p ∈ Nat.primesLE m, (1 : ℝ) / 2 := by
        apply Finset.sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by norm_num)
        exact_mod_cast Nat.two_le_of_mem_primesLE hp
    _ = (Nat.primesLE m).card / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ m / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast GppPrimeCountExplicit.prime_count_le m

end GppReciprocalExplicitUpper

#print axioms GppReciprocalExplicitUpper.reciprocal_sum_le

namespace GppMertensExplicitUpper

theorem mertens_sum_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ Nat.primesLE m, Real.log p / p ≤
      m * Real.log m / 2 := by
  have hlogm : (0 : ℝ) ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast hm.trans' (by norm_num))
  calc ∑ p ∈ Nat.primesLE m, Real.log p / p
      ≤ ∑ _p ∈ Nat.primesLE m, Real.log m / 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hlogp : Real.log p ≤ Real.log m :=
          Real.log_le_log
            (by exact_mod_cast hp2.trans' (by norm_num))
            (by exact_mod_cast Nat.le_of_mem_primesLE hp)
        have hlogp0 : (0 : ℝ) ≤ Real.log p :=
          Real.log_nonneg
            (by exact_mod_cast hp2.trans' (by norm_num))
        rw [div_le_div_iff (by positivity : (0 : ℝ) < p)
          (by norm_num : (0 : ℝ) < 2)]
        nlinarith
    _ = (Nat.primesLE m).card * Real.log m / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ m * Real.log m / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ hlogm
        exact_mod_cast GppPrimeCountExplicit.prime_count_le m

end GppMertensExplicitUpper

#print axioms GppMertensExplicitUpper.mertens_sum_le

namespace GppSlopeExplicitUpper

theorem slope_sum_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p ≤
      2 * m * (Real.log m) ^ 2 := by
  have hlogm : (0 : ℝ) ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast hm.trans' (by norm_num))
  calc ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p
      ≤ ∑ _p ∈ Nat.primesLE m, 2 * (Real.log m) ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
        have hlogp : Real.log p ≤ Real.log m :=
          Real.log_le_log
            (by exact_mod_cast hp2.trans' (by norm_num))
            (by exact_mod_cast Nat.le_of_mem_primesLE hp)
        have hlogp0 : (0 : ℝ) ≤ Real.log p :=
          Real.log_nonneg
            (by exact_mod_cast hp2.trans' (by norm_num))
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
        nlinarith [sq_nonneg (Real.log m - Real.log p)]
    _ = (Nat.primesLE m).card * (2 * (Real.log m) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * m * (Real.log m) ^ 2 := by
        have hcard : ((Nat.primesLE m).card : ℝ) ≤ m := by
          exact_mod_cast GppPrimeCountExplicit.prime_count_le m
        nlinarith [sq_nonneg (Real.log m)]

end GppSlopeExplicitUpper

#print axioms GppSlopeExplicitUpper.slope_sum_le

namespace GppExplicitWindowSix

open ArithmeticFunction

theorem explicit_window_six {m : ℕ} (hm : 2 ≤ m) :
    (Nat.primesLE m).card ≤ m ∧
    ∑ p ∈ Nat.primesLE m, Real.log p ≤ m * Real.log m ∧
    ∑ d ∈ Finset.Ioc 0 m, Λ d ≤ m * Real.log m ∧
    ∑ p ∈ Nat.primesLE m, (1 : ℝ) / p ≤ m / 2 ∧
    ∑ p ∈ Nat.primesLE m, Real.log p / p ≤
      m * Real.log m / 2 ∧
    ∑ p ∈ Nat.primesLE m, 4 * (Real.log p) ^ 2 / p ≤
      2 * m * (Real.log m) ^ 2 :=
  ⟨GppPrimeCountExplicit.prime_count_le m,
    GppThetaExplicitUpper.theta_le_card_mul_log hm,
    GppLambdaExplicitUpper.lambda_sum_le m,
    GppReciprocalExplicitUpper.reciprocal_sum_le m,
    GppMertensExplicitUpper.mertens_sum_le hm,
    GppSlopeExplicitUpper.slope_sum_le hm⟩

end GppExplicitWindowSix

#print axioms GppExplicitWindowSix.explicit_window_six
