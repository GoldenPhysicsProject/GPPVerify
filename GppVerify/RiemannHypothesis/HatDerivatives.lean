/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.HatPoleEnclosure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Derivatives of `ĥ_a` and their bounds

`hatDeriv a j t = ∫ x, flintBump a x * (± x ^ j * trig (t * x))`, differentiated under
the integral sign with the dominating bound `flintBump a x * a ^ (j + 1)`, and
`|hatDeriv a j t| ≤ (13/20) ^ (j + 1) * (444/1000)` for `a ≤ 13/20` from
`∫ flintBump a = a * moment 0 ≤ a * 444/1000`.
-/

open Set MeasureTheory Filter Topology GppWindowCrossing GppMoments GppHat

namespace GppHatDeriv

/-- The integrand of the `j`-th derivative of `ĥ_a`. -/
noncomputable def hatIntegrand (a : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => flintBump a x * Real.cos (t * x)
  | 1, x, t => flintBump a x * (-x * Real.sin (t * x))
  | 2, x, t => flintBump a x * (-x ^ 2 * Real.cos (t * x))
  | 3, x, t => flintBump a x * (x ^ 3 * Real.sin (t * x))
  | 4, x, t => flintBump a x * (x ^ 4 * Real.cos (t * x))
  | _ + 5, _, _ => 0

/-- The derivative chain of `ĥ_a`. -/
noncomputable def hatDeriv (a : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, hatIntegrand a j x t

/-- Bounds on `hatDeriv a j t` for `a ≤ 13/20`. -/
noncomputable def hatBound (j : ℕ) : ℝ := (13 / 20) ^ (j + 1) * (444 / 1000)

theorem continuous_flintBump' (a : ℝ) : Continuous (flintBump a) :=
  continuous_bumpProfile.comp (continuous_id.div_const a)

theorem hasCompactSupport_flintBump {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (flintBump a) := by
  refine (isCompact_Icc (a := -a) (b := a)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hcon
  apply hx
  simp only [Function.mem_support, not_not]
  refine GppHat.flintBump_eq_zero_of_abs_ge ha ?_
  simp only [mem_Icc, not_and, not_le] at hcon
  rcases le_total x (-a) with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · have := hcon h
    rw [abs_of_nonneg (by linarith)]
    exact this.le

theorem continuous_hatIntegrand {a : ℝ} {j : ℕ} (hj : j ≤ 4) (t : ℝ) :
    Continuous fun x => hatIntegrand a j x t := by
  interval_cases j <;> simp only [hatIntegrand] <;>
    exact (continuous_flintBump' a).mul (by fun_prop)

theorem hasCompactSupport_hatIntegrand {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 4)
    (t : ℝ) : HasCompactSupport fun x => hatIntegrand a j x t := by
  refine (isCompact_Icc (a := -a) (b := a)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hcon
  apply hx
  simp only [Function.mem_support, not_not]
  have h0 : flintBump a x = 0 := by
    refine GppHat.flintBump_eq_zero_of_abs_ge ha ?_
    simp only [mem_Icc, not_and, not_le] at hcon
    rcases le_total x (-a) with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := hcon h
      rw [abs_of_nonneg (by linarith)]
      exact this.le
  interval_cases j <;> simp [hatIntegrand, h0]

theorem integrable_hatIntegrand {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 4) (t : ℝ) :
    Integrable (fun x => hatIntegrand a j x t) :=
  (continuous_hatIntegrand hj t).integrable_of_hasCompactSupport
    (hasCompactSupport_hatIntegrand ha hj t)

theorem abs_hatIntegrand_le {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 4) (x t : ℝ) :
    |hatIntegrand a j x t| ≤ flintBump a x * a ^ j := by
  rcases le_total a |x| with hx | hx
  · interval_cases j <;>
      simp [hatIntegrand, GppHat.flintBump_eq_zero_of_abs_ge ha hx]
  · have hfb : 0 ≤ flintBump a x := flintBump_nonneg a x
    have hpow : |x| ^ j ≤ a ^ j := pow_le_pow_left₀ (abs_nonneg x) hx j
    interval_cases j <;> simp only [hatIntegrand, abs_mul, abs_of_nonneg hfb] <;>
      refine mul_le_mul_of_nonneg_left ?_ hfb
    · calc |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
        _ = a ^ 0 := by simp
    · rw [abs_neg]
      calc |x| * |Real.sin (t * x)| ≤ a ^ 1 * 1 :=
            mul_le_mul (by simpa using hpow) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = a ^ 1 := mul_one _
    · rw [abs_neg, abs_pow]
      calc |x| ^ 2 * |Real.cos (t * x)| ≤ a ^ 2 * 1 :=
            mul_le_mul hpow (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = a ^ 2 := mul_one _
    · rw [abs_pow]
      calc |x| ^ 3 * |Real.sin (t * x)| ≤ a ^ 3 * 1 :=
            mul_le_mul hpow (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = a ^ 3 := mul_one _
    · rw [abs_pow]
      calc |x| ^ 4 * |Real.cos (t * x)| ≤ a ^ 4 * 1 :=
            mul_le_mul hpow (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = a ^ 4 := mul_one _

theorem hasDerivAt_hatIntegrand {a : ℝ} {j : ℕ} (hj : j ≤ 3) (x t : ℝ) :
    HasDerivAt (fun s => hatIntegrand a j x s) (hatIntegrand a (j + 1) x t) t := by
  have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
    simpa using (hasDerivAt_id t).mul_const x
  interval_cases j
  · have h := ((Real.hasDerivAt_cos (t * x)).comp t hlin).const_mul (flintBump a x)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [hatIntegrand]
    · simp only [hatIntegrand]
      ring
  · have h := (((Real.hasDerivAt_sin (t * x)).comp t hlin).const_mul (-x)).const_mul
      (flintBump a x)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [hatIntegrand]
      ring
    · simp only [hatIntegrand]
      ring
  · have h := (((Real.hasDerivAt_cos (t * x)).comp t hlin).const_mul (-x ^ 2)).const_mul
      (flintBump a x)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [hatIntegrand]
      ring
    · simp only [hatIntegrand]
      ring
  · have h := (((Real.hasDerivAt_sin (t * x)).comp t hlin).const_mul (x ^ 3)).const_mul
      (flintBump a x)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [hatIntegrand]
      ring
    · simp only [hatIntegrand]
      ring

theorem hasDerivAt_hatDeriv {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 3) (t : ℝ) :
    HasDerivAt (hatDeriv a j) (hatDeriv a (j + 1) t) t := by
  have hbound_int : Integrable fun x => flintBump a x * a ^ (j + 1) :=
    ((continuous_flintBump' a).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hasCompactSupport_flintBump ha))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => hatIntegrand a j x s)
    (F' := fun s x => hatIntegrand a (j + 1) x s)
    (bound := fun x => flintBump a x * a ^ (j + 1))
    (s := Set.univ) (x₀ := t)
    univ_mem
    (by filter_upwards with s
        exact (integrable_hatIntegrand ha (by omega) s).aestronglyMeasurable)
    (integrable_hatIntegrand ha (by omega) t)
    (integrable_hatIntegrand ha (by omega) t).aestronglyMeasurable
    (by filter_upwards with x s _
        rw [Real.norm_eq_abs]
        exact abs_hatIntegrand_le ha (by omega) x s)
    hbound_int
    (by filter_upwards with x s _
        exact hasDerivAt_hatIntegrand hj x s)).2
  exact h

theorem integral_flintBump {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, flintBump a x) = a * moment 0 := by
  have h1 : flintHat a 0 = ∫ x : ℝ, flintBump a x := by
    unfold flintHat
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  have h2 : flintHat a 0 = a * moment 0 := by
    rw [flintHat_eq ha]
    congr 1
    unfold moment
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp
  rw [← h1, h2]

theorem abs_hatDeriv_le {a : ℝ} (ha : a ∈ Icc (3 / 5) (13 / 20)) {j : ℕ} (hj : j ≤ 4)
    (t : ℝ) : |hatDeriv a j t| ≤ hatBound j := by
  have haR : (0 : ℝ) < a := by linarith [ha.1]
  have ha65 : a ≤ 13 / 20 := ha.2
  unfold hatDeriv hatBound
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hbound_int : Integrable fun x => flintBump a x * a ^ j :=
    ((continuous_flintBump' a).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hasCompactSupport_flintBump haR))
  refine le_trans (integral_mono_ae (integrable_hatIntegrand haR hj t |>.norm)
    hbound_int
    (ae_of_all _ fun x => by
      show ‖hatIntegrand a j x t‖ ≤ flintBump a x * a ^ j
      rw [Real.norm_eq_abs]
      exact abs_hatIntegrand_le haR hj x t)) ?_
  rw [← integral_mul_const, integral_flintBump haR]
  have hm0 := moment_zero_le
  have hnn := moment_nonneg 0
  have h1 : a * moment 0 * a ^ j ≤ 13 / 20 * (444 / 1000) * (13 / 20) ^ j := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ haR.le ha65 j) (by positivity) ?_
    · exact mul_le_mul ha65 hm0 hnn (by norm_num)
    · positivity
  refine le_trans h1 (le_of_eq ?_)
  rw [pow_succ]
  ring

theorem hatDeriv_zero (a t : ℝ) : hatDeriv a 0 t = flintHat a t := rfl

end GppHatDeriv

#print axioms GppHatDeriv.hasDerivAt_hatDeriv
#print axioms GppHatDeriv.abs_hatDeriv_le
