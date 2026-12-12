/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.WindowCrossingMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Enclosures of `ĥ_a(t)` and `pole(a)`

Taylor expansion of `cos (a t u)` and `cosh (a u / 2)` to ten terms against the banked
moment enclosures `momentLit k`, with the tail bounded by a geometric comparison.
`flintHat a t = a * ∫₋₁¹ bumpProfile u * cos (a t u) du` and
`poleTerm (flintBump a) = 2a * ∫₋₁¹ bumpProfile u * cosh (a u / 2) du` by the support
of the bump and the substitution `x = a u`.
-/

open Set MeasureTheory intervalIntegral GppWindowCrossing GppIvl GppMoments
  GppArithmeticReflection

namespace GppHat

/-- Geometric tail bound: if `a (k+1) ≤ a k / 25` and `a k ≥ 0`, then
`∑' k, a k ≤ (25/24) * a 0`. -/
theorem tsum_le_of_ratio {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hr : ∀ k, a (k + 1) ≤ a k / 25) : ∑' k, a k ≤ 25 / 24 * a 0 := by
  have hbound : ∀ k, a k ≤ a 0 * (1 / 25) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans (hr k) ?_
      rw [pow_succ]
      have h25 : (0 : ℝ) ≤ 1 / 25 := by norm_num
      calc a k / 25 ≤ (a 0 * (1 / 25) ^ k) / 25 := by linarith [ih]
        _ = a 0 * ((1 / 25) ^ k * (1 / 25)) := by ring
  have hsumm : Summable a :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (r := (1 : ℝ) / 25) (by norm_num) (by norm_num)
      |>.mul_left (a 0)) (fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha k)]
        exact hbound k)
  calc ∑' k, a k ≤ ∑' k, a 0 * (1 / 25) ^ k :=
        hsumm.tsum_le_tsum hbound
          ((summable_geometric_of_lt_one (r := (1 : ℝ) / 25) (by norm_num) (by norm_num)).mul_left _)
    _ = 25 / 24 * a 0 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (r := (1 : ℝ) / 25) (by norm_num) (by norm_num)]
        field_simp
        ring

/-- Taylor tail for `cos` at ten terms. -/
theorem abs_cos_sub_sum_le {y : ℝ} (hy : |y| ≤ 41 / 10) :
    |Real.cos y - ∑ k ∈ Finset.range 10, (-1) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)|
      ≤ 1 / 1000000 := by
  have htail : Real.cos y - ∑ k ∈ Finset.range 10, (-1) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)
      = ∑' k, (-1) ^ (k + 10) * y ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) := by
    rw [Real.cos_eq_tsum]
    have h := (Real.hasSum_cos y).summable.sum_add_tsum_nat_add 10
    linarith [h]
  rw [htail, ← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm ?_) ?_
  · exact Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 25) (by norm_num)
        |>.mul_left (|y| ^ 20 / ((20).factorial : ℝ)))
      (fun k => by
        rw [norm_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow]
        simp only [abs_neg, abs_one, one_pow]
        have hterm : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)
            ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k := by
          induction k with
          | zero => simp
          | succ k ih =>
            have hratio : |y| ^ (2 * (k + 1 + 10)) / ((2 * (k + 1 + 10)).factorial : ℝ)
                ≤ (|y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)) / 25 := by
              have hfact : ((2 * (k + 1 + 10)).factorial : ℝ)
                  = (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ) := by
                have e1 : 2 * (k + 1 + 10) = (2 * (k + 10) + 1) + 1 := by ring
                rw [e1, Nat.factorial_succ, Nat.factorial_succ]
                push_cast
                ring
              rw [hfact]
              have hpow : |y| ^ (2 * (k + 1 + 10)) = |y| ^ (2 * (k + 10)) * y ^ 2 := by
                rw [← sq_abs y, ← pow_add]
                congr 1
              rw [hpow]
              have hy2 : y ^ 2 ≤ (41 / 10) ^ 2 := by
                rw [← sq_abs y]
                exact pow_le_pow_left₀ (abs_nonneg y) hy 2
              have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have hF : (0 : ℝ) < ((2 * (k + 10)).factorial : ℝ) := by positivity
              have hrhs : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) / 25
                  = (|y| ^ (2 * (k + 10)) * ((2 * k + 22) * (2 * k + 21) / 25))
                    / ((2 * k + 22) * (2 * k + 21)
                      * ((2 * (k + 10)).factorial : ℝ)) := by
                field_simp
              rw [hrhs, div_le_div_iff_of_pos_right (by positivity :
                (0:ℝ) < (2 * k + 22) * (2 * k + 21)
                  * ((2 * (k + 10)).factorial : ℝ))]
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg y) _)
              nlinarith [hy2, hk]
            refine le_trans hratio ?_
            calc (|y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)) / 25
                ≤ (|y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k) / 25 := by
                  linarith [ih]
              _ = |y| ^ 20 / ((20).factorial : ℝ) * ((1 / 25) ^ k * (1 / 25)) := by ring
              _ ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ (k + 1) := by
                    rw [pow_succ (1 / 25 : ℝ) k]
                    exact le_rfl
        try simp only [one_mul]
        calc |y| ^ (2 * (k + 10)) / |((2 * (k + 10)).factorial : ℝ)|
            = |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) := by
              nth_rewrite 2 [abs_of_nonneg (Nat.cast_nonneg ((2 * (k + 10)).factorial))]
          _ ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k := hterm)
  · refine le_trans (tsum_le_of_ratio (fun k => by positivity) (fun k => ?_)) ?_
    · simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * (k + 10)).factorial : ℝ)),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * (k + 1 + 10)).factorial : ℝ))]
      have hfact : ((2 * (k + 1 + 10)).factorial : ℝ)
          = (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ) := by
        have e1 : 2 * (k + 1 + 10) = (2 * (k + 10) + 1) + 1 := by ring
        rw [e1, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfact]
      have hpow : |y| ^ (2 * (k + 1 + 10)) = |y| ^ (2 * (k + 10)) * y ^ 2 := by
        rw [← sq_abs y, ← pow_add]
        congr 1
      rw [hpow]
      have hy2 : y ^ 2 ≤ (41 / 10) ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hF : (0 : ℝ) < ((2 * (k + 10)).factorial : ℝ) := by positivity
      have hrhs : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) / 25
          = (|y| ^ (2 * (k + 10)) * ((2 * k + 22) * (2 * k + 21) / 25))
            / ((2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ)) := by
        field_simp
      try simp only [one_mul]
      rw [hrhs, div_le_div_iff_of_pos_right (by positivity :
        (0:ℝ) < (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg y) _)
      nlinarith [hy2, hk]
    · have h0 : ‖(-1 : ℝ) ^ (0 + 10) * y ^ (2 * (0 + 10)) / ((2 * (0 + 10)).factorial : ℝ)‖
          = |y| ^ 20 / ((20).factorial : ℝ) := by
        norm_num [Real.norm_eq_abs, abs_div, abs_pow]
      rw [h0]
      have hy20 : |y| ^ 20 ≤ (41 / 10) ^ 20 :=
        pow_le_pow_left₀ (abs_nonneg y) hy 20
      have hF : (0 : ℝ) < ((20).factorial : ℝ) := by positivity
      calc 25 / 24 * (|y| ^ 20 / ((20).factorial : ℝ))
          ≤ 25 / 24 * ((41 / 10) ^ 20 / ((20).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hy20 (inv_nonneg.mpr hF.le)
            simpa [div_eq_mul_inv] using hmul
        _ ≤ 1 / 1000000 := by norm_num [Nat.factorial]

/-- Taylor tail for `cosh` at ten terms. -/
theorem abs_cosh_sub_sum_le {y : ℝ} (hy : |y| ≤ 1 / 3) :
    |Real.cosh y - ∑ k ∈ Finset.range 10, y ^ (2 * k) / ((2 * k).factorial : ℝ)|
      ≤ 1 / 10000000 := by
  have htail : Real.cosh y - ∑ k ∈ Finset.range 10, y ^ (2 * k) / ((2 * k).factorial : ℝ)
      = ∑' k, y ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) := by
    rw [Real.cosh_eq_tsum]
    have h := (Real.hasSum_cosh y).summable.sum_add_tsum_nat_add 10
    linarith [h]
  rw [htail, ← Real.norm_eq_abs]
  have hcos := abs_cos_sub_sum_le (y := y) (by linarith [hy, abs_nonneg y])
  refine le_trans (norm_tsum_le_tsum_norm ?_) ?_
  · exact Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 25) (by norm_num)
        |>.mul_left (|y| ^ 20 / ((20).factorial : ℝ)))
      (fun k => by
        rw [norm_norm, Real.norm_eq_abs, abs_div, abs_pow]
        have hterm : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)
            ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k := by
          induction k with
          | zero => simp
          | succ k ih =>
            have hratio : |y| ^ (2 * (k + 1 + 10)) / ((2 * (k + 1 + 10)).factorial : ℝ)
                ≤ (|y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)) / 25 := by
              have hfact : ((2 * (k + 1 + 10)).factorial : ℝ)
                  = (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ) := by
                have e1 : 2 * (k + 1 + 10) = (2 * (k + 10) + 1) + 1 := by ring
                rw [e1, Nat.factorial_succ, Nat.factorial_succ]
                push_cast
                ring
              rw [hfact]
              have hpow : |y| ^ (2 * (k + 1 + 10)) = |y| ^ (2 * (k + 10)) * y ^ 2 := by
                rw [← sq_abs y, ← pow_add]
                congr 1
              rw [hpow]
              have hy2 : y ^ 2 ≤ (41 / 10) ^ 2 := by
                rw [← sq_abs y]
                exact pow_le_pow_left₀ (abs_nonneg y) (by linarith [hy]) 2
              have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have hF : (0 : ℝ) < ((2 * (k + 10)).factorial : ℝ) := by positivity
              have hrhs : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) / 25
                  = (|y| ^ (2 * (k + 10)) * ((2 * k + 22) * (2 * k + 21) / 25))
                    / ((2 * k + 22) * (2 * k + 21)
                      * ((2 * (k + 10)).factorial : ℝ)) := by
                field_simp
              rw [hrhs, div_le_div_iff_of_pos_right (by positivity :
                (0:ℝ) < (2 * k + 22) * (2 * k + 21)
                  * ((2 * (k + 10)).factorial : ℝ))]
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg y) _)
              nlinarith [hy2, hk]
            refine le_trans hratio ?_
            calc (|y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ)) / 25
                ≤ (|y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k) / 25 := by
                  linarith [ih]
              _ = |y| ^ 20 / ((20).factorial : ℝ) * ((1 / 25) ^ k * (1 / 25)) := by ring
              _ ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ (k + 1) := by
                    rw [pow_succ (1 / 25 : ℝ) k]
                    exact le_rfl
        try simp only [one_mul]
        calc |y| ^ (2 * (k + 10)) / |((2 * (k + 10)).factorial : ℝ)|
            = |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) := by
              nth_rewrite 2 [abs_of_nonneg (Nat.cast_nonneg ((2 * (k + 10)).factorial))]
          _ ≤ |y| ^ 20 / ((20).factorial : ℝ) * (1 / 25) ^ k := hterm)
  · refine le_trans (tsum_le_of_ratio (fun k => by positivity) (fun k => ?_)) ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * (k + 10)).factorial : ℝ)),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * (k + 1 + 10)).factorial : ℝ))]
      have hfact : ((2 * (k + 1 + 10)).factorial : ℝ)
          = (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ) := by
        have e1 : 2 * (k + 1 + 10) = (2 * (k + 10) + 1) + 1 := by ring
        rw [e1, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfact]
      have hpow : |y| ^ (2 * (k + 1 + 10)) = |y| ^ (2 * (k + 10)) * y ^ 2 := by
        rw [← sq_abs y, ← pow_add]
        congr 1
      rw [hpow]
      have hy2 : y ^ 2 ≤ (41 / 10) ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) (by linarith [hy]) 2
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hF : (0 : ℝ) < ((2 * (k + 10)).factorial : ℝ) := by positivity
      have hrhs : |y| ^ (2 * (k + 10)) / ((2 * (k + 10)).factorial : ℝ) / 25
          = (|y| ^ (2 * (k + 10)) * ((2 * k + 22) * (2 * k + 21) / 25))
            / ((2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ)) := by
        field_simp
      try simp only [one_mul]
      rw [hrhs, div_le_div_iff_of_pos_right (by positivity :
        (0:ℝ) < (2 * k + 22) * (2 * k + 21) * ((2 * (k + 10)).factorial : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg y) _)
      nlinarith [hy2, hk]
    · have h0 : ‖y ^ (2 * (0 + 10)) / ((2 * (0 + 10)).factorial : ℝ)‖
          = |y| ^ 20 / ((20).factorial : ℝ) := by
        norm_num [Real.norm_eq_abs, abs_div, abs_pow]
      rw [h0]
      have hy20 : |y| ^ 20 ≤ (1 / 3) ^ 20 :=
        pow_le_pow_left₀ (abs_nonneg y) hy 20
      have hF : (0 : ℝ) < ((20).factorial : ℝ) := by positivity
      calc 25 / 24 * (|y| ^ 20 / ((20).factorial : ℝ))
          ≤ 25 / 24 * ((1 / 3) ^ 20 / ((20).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hy20 (inv_nonneg.mpr hF.le)
            simpa [div_eq_mul_inv] using hmul
        _ ≤ 1 / 10000000 := by norm_num [Nat.factorial]

/-- `flintBump a` vanishes outside `[-a, a]` for `a > 0`. -/
theorem flintBump_eq_zero_of_abs_ge {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    flintBump a x = 0 := by
  unfold flintBump
  refine bumpProfile_eq_zero_of_abs_ge ?_
  rw [abs_div, abs_of_pos ha]
  exact (le_div_iff₀ ha).mpr (by simpa using hx)

/-- Whole-line integral of a bump-weighted integrand, as an interval integral. -/
theorem integral_bump_eq {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ∀ x, flintBump a x = 0 → g x = 0) :
    (∫ x : ℝ, g x) = ∫ x in (-a)..a, g x := by
  rw [intervalIntegral.integral_of_le (by linarith [ha] : -a ≤ a)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  refine hg x (flintBump_eq_zero_of_abs_ge ha ?_)
  simp only [mem_Ioc, not_and, not_le] at hx
  rcases le_total x (-a) with h | h
  · rw [abs_of_nonpos (by linarith [ha, h])]
    linarith
  · rcases lt_or_eq_of_le h with hlt | heq
    · have hax : a < x := hx hlt
      rw [abs_of_nonneg (by linarith [ha, hax])]
      exact hax.le
    · rw [← heq, abs_neg, abs_of_pos ha]

theorem flintHat_eq {a t : ℝ} (ha : 0 < a) :
    flintHat a t = a * ∫ u in (-1)..1, bumpProfile u * Real.cos (a * t * u) := by
  unfold flintHat
  rw [integral_bump_eq ha (g := fun x => flintBump a x * Real.cos (t * x))
    (fun x hx => by rw [hx, zero_mul])]
  have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (f := fun x => flintBump a x * Real.cos (t * x)) (c := a) (ne_of_gt ha)
  rw [show a * (-1 : ℝ) = -a by ring, mul_one] at h
  have h2 : (∫ x in (-a)..a, flintBump a x * Real.cos (t * x))
      = a * ∫ u in (-1)..1, flintBump a (a * u) * Real.cos (t * (a * u)) := by
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul]
  rw [h2]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold flintBump
  rw [mul_div_cancel_left₀ u (ne_of_gt ha)]
  ring_nf

theorem pole_eq {a : ℝ} (ha : 0 < a) :
    poleTerm (flintBump a)
      = 2 * a * ∫ u in (-1)..1, bumpProfile u * Real.cosh (a * u / 2) := by
  unfold poleTerm
  rw [integral_bump_eq ha (g := fun x => flintBump a x * (2 * Real.cosh (x / 2)))
    (fun x hx => by rw [hx, zero_mul])]
  have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (f := fun x => flintBump a x * (2 * Real.cosh (x / 2))) (c := a) (ne_of_gt ha)
  rw [show a * (-1 : ℝ) = -a by ring, mul_one] at h
  have h2 : (∫ x in (-a)..a, flintBump a x * (2 * Real.cosh (x / 2)))
      = a * ∫ u in (-1)..1, flintBump a (a * u) * (2 * Real.cosh (a * u / 2)) := by
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul]
  rw [h2, show (2 * a) * (∫ u in (-1)..1, bumpProfile u * Real.cosh (a * u / 2))
      = a * (2 * ∫ u in (-1)..1, bumpProfile u * Real.cosh (a * u / 2)) by ring,
    ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  show flintBump a (a * u) * (2 * Real.cosh (a * u / 2))
    = 2 * (bumpProfile u * Real.cosh (a * u / 2))
  unfold flintBump
  rw [mul_div_cancel_left₀ u (ne_of_gt ha)]
  ring

/-- Node enclosure of `flintHat a t` at rational `a, t`. -/
def hatI (a t : ℚ) : Ivl :=
  scaleI a (addI (sumI ((List.range 10).map fun k =>
      scaleI ((-1) ^ k * (a * t) ^ (2 * k) / ((2 * k).factorial : ℚ)) (momentLit k)))
    ⟨-1 / 1000000, 1 / 1000000⟩)

/-- Enclosure of `poleTerm (flintBump a)` at rational `a`. -/
def poleI (a : ℚ) : Ivl :=
  scaleI (2 * a) (addI (sumI ((List.range 10).map fun k =>
      scaleI ((a / 2) ^ (2 * k) / ((2 * k).factorial : ℚ)) (momentLit k)))
    ⟨-1 / 10000000, 1 / 10000000⟩)

theorem moment_zero_le : moment 0 ≤ 444 / 1000 := by
  have h := mem_momentLit (k := 0) (by norm_num)
  refine le_trans h.2 ?_
  norm_num [momentLit]

theorem mem_hatI {a t : ℚ} (ha : a ∈ Icc (3 / 5) (13 / 20))
    (ht : t ∈ Icc 0 (629 / 100)) : Mem (flintHat a t) (hatI a t) := by
  have haR : (0 : ℝ) < a := by
    have h1 : (3 / 5 : ℚ) ≤ a := ha.1
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 3 / 5) h1
  have ha65 : (a : ℝ) ≤ 13 / 20 := by
    have h2 : ((a : ℚ) : ℝ) ≤ ((13 / 20 : ℚ) : ℝ) := by exact_mod_cast ha.2
    norm_num at h2
    exact h2
  have ht629 : (t : ℝ) ≤ 629 / 100 := by
    have h2 : ((t : ℚ) : ℝ) ≤ ((629 / 100 : ℚ) : ℝ) := by exact_mod_cast ht.2
    norm_num at h2
    exact h2
  have ht0 : (0 : ℝ) ≤ t := by have h := ht.1; exact_mod_cast h
  -- decomposition of the integral
  have hdecomp : (∫ u in (-1)..1, bumpProfile u * Real.cos (a * t * u))
      = (∑ k ∈ Finset.range 10,
          ((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k)
        + ∫ u in (-1)..1, bumpProfile u
            * (Real.cos (a * t * u)
              - ∑ k ∈ Finset.range 10, (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have hint1 : ∀ k ∈ Finset.range 10, IntervalIntegrable
        (fun u => bumpProfile u
          * (((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * u ^ (2 * k)))
        volume (-1) 1 := by
      intro k _
      exact (continuous_bumpProfile.mul
        (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u => bumpProfile u
        * (Real.cos (a * t * u)
          - ∑ k ∈ Finset.range 10, (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ)))
        volume (-1) 1 := by
      refine (continuous_bumpProfile.mul ?_).intervalIntegrable _ _
      refine (Real.continuous_cos.comp (by fun_prop)).sub ?_
      exact continuous_finset_sum _ fun k _ => by fun_prop
    have hsum : (∫ u in (-1)..1, bumpProfile u * Real.cos (a * t * u))
        = (∫ u in (-1)..1, ∑ k ∈ Finset.range 10, bumpProfile u
            * (((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * u ^ (2 * k)))
          + ∫ u in (-1)..1, bumpProfile u
              * (Real.cos (a * t * u)
                - ∑ k ∈ Finset.range 10, (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      have hadd := intervalIntegral.integral_add
        (IntervalIntegrable.sum _ hint1) hint2
      simp only [Finset.sum_apply] at hadd
      rw [← hadd]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hS : (∑ k ∈ Finset.range 10, bumpProfile u
            * ((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ) * u ^ (2 * k)))
          = bumpProfile u * ∑ k ∈ Finset.range 10,
              (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hS]
      ring
    rw [hsum, intervalIntegral.integral_finsetSum hint1]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have hrem : |∫ u in (-1)..1, bumpProfile u
        * (Real.cos (a * t * u)
          - ∑ k ∈ Finset.range 10, (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ))|
      ≤ 1 / 1000000 := by
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) ?_
    refine le_trans (intervalIntegral.integral_mono_on
      (g := fun u => bumpProfile u * (1 / 1000000)) (by norm_num)
      ?_ ?_ ?_) ?_
    · exact ((continuous_bumpProfile.mul (by fun_prop :
        Continuous fun u => Real.cos (a * t * u)
          - ∑ k ∈ Finset.range 10, (-1) ^ k * (a * t * u) ^ (2 * k) / ((2 * k).factorial : ℝ))).norm).intervalIntegrable _ _
    · exact (continuous_bumpProfile.mul continuous_const).intervalIntegrable _ _
    · intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpProfile_nonneg u)]
      refine mul_le_mul_of_nonneg_left ?_ (bumpProfile_nonneg u)
      refine abs_cos_sub_sum_le ?_
      have hu1 : |u| ≤ 1 := by
        rw [abs_le]
        exact ⟨hu.1, hu.2⟩
      calc |(a : ℝ) * t * u| = a * t * |u| := by
            rw [abs_mul, abs_mul, abs_of_pos haR, abs_of_nonneg ht0]
        _ ≤ 13 / 20 * (629 / 100) * 1 := by
            refine mul_le_mul (mul_le_mul ha65 ht629 ht0 (by norm_num)) hu1
              (abs_nonneg u) (by positivity)
        _ ≤ 41 / 10 := by norm_num
    · have hconst : (∫ u in (-1)..1, bumpProfile u * (1 / 1000000))
          = (1 / 1000000) * ∫ u in (-1)..1, bumpProfile u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hconst]
      have hm0 : (∫ u in (-1)..1, bumpProfile u) = moment 0 := by
        unfold moment
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp
      rw [hm0]
      have := moment_zero_le
      have hnn := moment_nonneg 0
      nlinarith [this, hnn]
  rw [flintHat_eq haR, hdecomp]
  refine mem_scaleI a (mem_addI ?_ ?_)
  · have hlist : ((List.range 10).map fun k =>
        ((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k).sum
        = ∑ k ∈ Finset.range 10,
            ((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k := by
      simp [Finset.sum_range_succ, List.sum_range_succ]
    rw [← hlist]
    refine mem_sumI (forall₂_map_of_forall fun k hk => ?_)
    simp only [List.mem_range] at hk
    have h := mem_scaleI ((-1) ^ k * (a * t) ^ (2 * k) / ((2 * k).factorial : ℚ))
      (mem_momentLit (by omega : k ≤ 9))
    have heq : ((-1) ^ k * ((a : ℝ) * t) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k
        = (((-1) ^ k * (a * t) ^ (2 * k) / ((2 * k).factorial : ℚ) : ℚ) : ℝ) * moment k := by
      push_cast
      ring
    rw [heq]
    exact h
  · constructor
    · push_cast
      linarith [abs_le.mp hrem |>.1]
    · push_cast
      linarith [abs_le.mp hrem |>.2]

theorem mem_poleI {a : ℚ} (ha : a ∈ Icc (3 / 5) (13 / 20)) :
    Mem (poleTerm (flintBump a)) (poleI a) := by
  have haR : (0 : ℝ) < a := by
    have h1 : (3 / 5 : ℚ) ≤ a := ha.1
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 3 / 5) h1
  have ha65 : (a : ℝ) ≤ 13 / 20 := by
    have h2 : ((a : ℚ) : ℝ) ≤ ((13 / 20 : ℚ) : ℝ) := by exact_mod_cast ha.2
    norm_num at h2
    exact h2
  have hdecomp : (∫ u in (-1)..1, bumpProfile u * Real.cosh (a * u / 2))
      = (∑ k ∈ Finset.range 10,
          (((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k)
        + ∫ u in (-1)..1, bumpProfile u
            * (Real.cosh (a * u / 2)
              - ∑ k ∈ Finset.range 10, (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have hint1 : ∀ k ∈ Finset.range 10, IntervalIntegrable
        (fun u => bumpProfile u
          * ((((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * u ^ (2 * k)))
        volume (-1) 1 := by
      intro k _
      exact (continuous_bumpProfile.mul
        (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u => bumpProfile u
        * (Real.cosh (a * u / 2)
          - ∑ k ∈ Finset.range 10, (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)))
        volume (-1) 1 := by
      refine (continuous_bumpProfile.mul ?_).intervalIntegrable _ _
      refine (Real.continuous_cosh.comp (by fun_prop)).sub ?_
      exact continuous_finset_sum _ fun k _ => by fun_prop
    have hsum : (∫ u in (-1)..1, bumpProfile u * Real.cosh (a * u / 2))
        = (∫ u in (-1)..1, ∑ k ∈ Finset.range 10, bumpProfile u
            * ((((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * u ^ (2 * k)))
          + ∫ u in (-1)..1, bumpProfile u
              * (Real.cosh (a * u / 2)
                - ∑ k ∈ Finset.range 10, (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      have hadd := intervalIntegral.integral_add
        (IntervalIntegrable.sum _ hint1) hint2
      simp only [Finset.sum_apply] at hadd
      rw [← hadd]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hS : (∑ k ∈ Finset.range 10, bumpProfile u
            * (((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ) * u ^ (2 * k)))
          = bumpProfile u * ∑ k ∈ Finset.range 10,
              (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hS]
      ring
    rw [hsum, intervalIntegral.integral_finsetSum hint1]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have hrem : |∫ u in (-1)..1, bumpProfile u
        * (Real.cosh (a * u / 2)
          - ∑ k ∈ Finset.range 10, (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))|
      ≤ 1 / 10000000 := by
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) ?_
    refine le_trans (intervalIntegral.integral_mono_on
      (g := fun u => bumpProfile u * (1 / 10000000)) (by norm_num)
      ?_ ?_ ?_) ?_
    · exact ((continuous_bumpProfile.mul (by fun_prop :
        Continuous fun u => Real.cosh (a * u / 2)
          - ∑ k ∈ Finset.range 10, (a * u / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))).norm).intervalIntegrable _ _
    · exact (continuous_bumpProfile.mul continuous_const).intervalIntegrable _ _
    · intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpProfile_nonneg u)]
      refine mul_le_mul_of_nonneg_left ?_ (bumpProfile_nonneg u)
      refine abs_cosh_sub_sum_le ?_
      have hu1 : |u| ≤ 1 := by
        rw [abs_le]
        exact ⟨hu.1, hu.2⟩
      calc |(a : ℝ) * u / 2| = a * |u| / 2 := by
            rw [abs_div, abs_mul, abs_of_pos haR]
            norm_num
        _ ≤ 13 / 20 * 1 / 2 := by
            have hmul := mul_le_mul ha65 hu1 (abs_nonneg u) (by norm_num)
            linarith [hmul]
        _ ≤ 1 / 3 := by norm_num
    · have hconst : (∫ u in (-1)..1, bumpProfile u * (1 / 10000000))
          = (1 / 10000000) * ∫ u in (-1)..1, bumpProfile u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hconst]
      have hm0 : (∫ u in (-1)..1, bumpProfile u) = moment 0 := by
        unfold moment
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp
      rw [hm0]
      have := moment_zero_le
      have hnn := moment_nonneg 0
      nlinarith [this, hnn]
  rw [pole_eq haR, hdecomp]
  have hscale : (2 : ℝ) * a = ((2 * a : ℚ) : ℝ) := by push_cast; ring
  rw [hscale]
  refine mem_scaleI (2 * a) (mem_addI ?_ ?_)
  · have hlist : ((List.range 10).map fun k =>
        (((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k).sum
        = ∑ k ∈ Finset.range 10,
            (((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k := by
      simp [Finset.sum_range_succ, List.sum_range_succ]
    rw [← hlist]
    refine mem_sumI (forall₂_map_of_forall fun k hk => ?_)
    simp only [List.mem_range] at hk
    have h := mem_scaleI ((a / 2) ^ (2 * k) / ((2 * k).factorial : ℚ))
      (mem_momentLit (by omega : k ≤ 9))
    have heq : (((a : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * moment k
        = (((a / 2) ^ (2 * k) / ((2 * k).factorial : ℚ) : ℚ) : ℝ) * moment k := by
      push_cast
      ring
    rw [heq]
    exact h
  · constructor
    · push_cast
      linarith [abs_le.mp hrem |>.1]
    · push_cast
      linarith [abs_le.mp hrem |>.2]

end GppHat

#print axioms GppHat.mem_hatI
#print axioms GppHat.mem_poleI
