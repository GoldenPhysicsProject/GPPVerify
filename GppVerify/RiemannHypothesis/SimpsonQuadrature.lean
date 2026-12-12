/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Simpson quadrature with a certified error bound

The enclosure infrastructure for the window-class crossing formalization
(`WindowCrossing`): composite Simpson's rule with an explicit error bound in terms of a
bound `M` on the fourth derivative, stated with explicit derivative functions
`f₁, f₂, f₃, f₄` so that applications discharge the hypotheses by derivative computation
rather than through `iteratedDeriv`.

* `simpson_error_le`: one panel `[m - h, m + h]`, error at most `2 * M * h ^ 5 / 45`.
* `simpson_composite_error_le`: `N` panels of width `w`, error at most
  `N * M * w ^ 5 / 720`.

The proof is Taylor expansion around the panel midpoint with the remainder bounded by
iterated integration of the fourth-derivative bound (`abs_le_of_hasDerivAt_bound`).
-/

open MeasureTheory Set intervalIntegral

namespace GppSimpson

/-- **Iterated remainder bound.** If `R` vanishes at `m`, has derivative `S` on
`[m - h, m + h]`, and `|S t| ≤ M * c * |t - m| ^ k` there, then
`|R x| ≤ M * c * |x - m| ^ (k + 1) / (k + 1)` there. -/
theorem abs_le_of_hasDerivAt_bound {R S : ℝ → ℝ} {m h M c : ℝ} {k : ℕ} (hh : 0 ≤ h)
    (hR : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt R (S x) x)
    (hS : ContinuousOn S (Icc (m - h) (m + h))) (hRm : R m = 0)
    (hbound : ∀ t ∈ Icc (m - h) (m + h), |S t| ≤ M * c * |t - m| ^ k)
    {x : ℝ} (hx : x ∈ Icc (m - h) (m + h)) :
    |R x| ≤ M * c * |x - m| ^ (k + 1) / (k + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hRx : R x = ∫ t in m..x, S t := by
    have hintS : IntervalIntegrable S volume m x := by
      rcases le_total m x with hmx | hmx
      · exact (hS.mono (Icc_subset_Icc (by linarith [hx.1]) hx.2)).intervalIntegrable_of_Icc hmx
      · exact ((hS.mono (Icc_subset_Icc hx.1 (by linarith [hx.2]))).intervalIntegrable_of_Icc
          hmx).symm
    rw [integral_eq_sub_of_hasDerivAt (fun y hy => hR y ?_) hintS, hRm, sub_zero]
    rw [mem_uIcc] at hy
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> constructor <;> linarith [hx.1, hx.2]
  rcases le_total m x with hmx | hmx
  · have hbound' : ∀ᵐ t : ℝ, t ∈ Ioc m x → ‖S t‖ ≤ M * c * (t - m) ^ k := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have htIcc : t ∈ Icc (m - h) (m + h) := ⟨by linarith [ht.1, hx.1, hx.2], by linarith [ht.2, hx.1, hx.2]⟩
      have h1 := hbound t htIcc
      have habs : |t - m| = t - m := abs_of_nonneg (by linarith [ht.1])
      rw [Real.norm_eq_abs]
      rwa [habs] at h1
    have hint : IntervalIntegrable (fun t => M * c * (t - m) ^ k) volume m x :=
      (by fun_prop : Continuous fun t => M * c * (t - m) ^ k).intervalIntegrable m x
    have hInt : ∫ t in m..x, M * c * (t - m) ^ k
        = M * c * (x - m) ^ (k + 1) / (k + 1) := by
      have hderiv : ∀ y ∈ uIcc m x,
          HasDerivAt (fun t => M * c * (t - m) ^ (k + 1) / (k + 1))
            (M * c * (y - m) ^ k) y := by
        intro y _
        have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ (k + 1))
            (((k : ℝ) + 1) * (y - m) ^ k) y := by
          have h1 := ((hasDerivAt_id y).sub_const m).pow (k + 1)
          refine h1.congr_deriv ?_
          rw [Nat.add_sub_cancel]
          simp only [id_eq]
          push_cast
          ring
        have h2 := (hpow.const_mul (M * c)).div_const ((k : ℝ) + 1)
        refine h2.congr_deriv ?_
        field_simp
      rw [integral_eq_sub_of_hasDerivAt hderiv hint]
      show M * c * (x - m) ^ (k + 1) / (k + 1) - M * c * (m - m) ^ (k + 1) / (k + 1) = _
      rw [sub_self, zero_pow (Nat.succ_ne_zero k)]
      ring
    calc |R x| = ‖∫ t in m..x, S t‖ := by rw [hRx, Real.norm_eq_abs]
      _ ≤ ∫ t in m..x, M * c * (t - m) ^ k :=
          norm_integral_le_of_norm_le hmx hbound' hint
      _ = M * c * (x - m) ^ (k + 1) / (k + 1) := hInt
      _ = M * c * |x - m| ^ (k + 1) / (k + 1) := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - m)]
  · have hbound' : ∀ᵐ t : ℝ, t ∈ Ioc x m → ‖S t‖ ≤ M * c * (m - t) ^ k := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have htIcc : t ∈ Icc (m - h) (m + h) := ⟨by linarith [ht.1, hx.1, hx.2], by linarith [ht.2, hx.1, hx.2]⟩
      have h1 := hbound t htIcc
      have habs : |t - m| = m - t := by
        rw [abs_of_nonpos (by linarith [ht.2] : t - m ≤ 0)]
        ring
      rw [Real.norm_eq_abs]
      rwa [habs] at h1
    have hint : IntervalIntegrable (fun t => M * c * (m - t) ^ k) volume x m :=
      (by fun_prop : Continuous fun t => M * c * (m - t) ^ k).intervalIntegrable x m
    have hInt : ∫ t in x..m, M * c * (m - t) ^ k
        = M * c * (m - x) ^ (k + 1) / (k + 1) := by
      have hderiv : ∀ y ∈ uIcc x m,
          HasDerivAt (fun t => -M * c * (m - t) ^ (k + 1) / (k + 1))
            (M * c * (m - y) ^ k) y := by
        intro y _
        have hpow : HasDerivAt (fun t : ℝ => (m - t) ^ (k + 1))
            (-(((k : ℝ) + 1) * (m - y) ^ k)) y := by
          have hbase : HasDerivAt (fun t : ℝ => m - t) (-1) y := by
            simpa using (hasDerivAt_id y).const_sub m
          have h1 := hbase.pow (k + 1)
          refine h1.congr_deriv ?_
          rw [Nat.add_sub_cancel]
          push_cast
          ring
        have h2 := (hpow.const_mul (-M * c)).div_const ((k : ℝ) + 1)
        refine h2.congr_deriv ?_
        field_simp
      rw [integral_eq_sub_of_hasDerivAt hderiv hint]
      show -M * c * (m - m) ^ (k + 1) / (k + 1) - -M * c * (m - x) ^ (k + 1) / (k + 1) = _
      rw [sub_self, zero_pow (Nat.succ_ne_zero k)]
      ring
    have hRx' : R x = -∫ t in x..m, S t := by
      rw [hRx, integral_symm]
    calc |R x| = ‖∫ t in x..m, S t‖ := by rw [hRx', abs_neg, Real.norm_eq_abs]
      _ ≤ ∫ t in x..m, M * c * (m - t) ^ k :=
          norm_integral_le_of_norm_le hmx hbound' hint
      _ = M * c * (m - x) ^ (k + 1) / (k + 1) := hInt
      _ = M * c * |x - m| ^ (k + 1) / (k + 1) := by
          have habs : |x - m| = m - x := by
            rw [abs_of_nonpos (by linarith : x - m ≤ 0)]
            ring
          rw [habs]

/-- **Simpson's rule on one panel, with certified error.** If `f` has derivative
functions `f₁, f₂, f₃, f₄` and `|f₄| ≤ M` on `[m - h, m + h]`, the Simpson approximation
`(h / 3) * (f (m - h) + 4 * f m + f (m + h))` differs from the integral by at most
`2 * M * h ^ 5 / 45`. -/
theorem simpson_error_le {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {m h M : ℝ} (hh : 0 < h)
    (h₁ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt f₂ (f₃ x) x)
    (h₄ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt f₃ (f₄ x) x)
    (hM : ∀ x ∈ Icc (m - h) (m + h), |f₄ x| ≤ M) :
    |(∫ x in (m - h)..(m + h), f x) - (h / 3) * (f (m - h) + 4 * f m + f (m + h))|
      ≤ 2 * M * h ^ 5 / 45 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM m ⟨by linarith, by linarith⟩)
  -- Taylor remainder functions around the midpoint `m`.
  set R₃ : ℝ → ℝ := fun x => f₃ x - f₃ m with hR₃
  set R₂ : ℝ → ℝ := fun x => f₂ x - f₂ m - (x - m) * f₃ m with hR₂
  set R₁ : ℝ → ℝ := fun x => f₁ x - f₁ m - (x - m) * f₂ m - (x - m) ^ 2 / 2 * f₃ m with hR₁
  set R : ℝ → ℝ := fun x => f x - f m - (x - m) * f₁ m - (x - m) ^ 2 / 2 * f₂ m
    - (x - m) ^ 3 / 6 * f₃ m with hR
  have hcont₃ : ContinuousOn f₃ (Icc (m - h) (m + h)) :=
    fun x hx => (h₄ x hx).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn f₂ (Icc (m - h) (m + h)) :=
    fun x hx => (h₃ x hx).continuousAt.continuousWithinAt
  have hcont₁ : ContinuousOn f₁ (Icc (m - h) (m + h)) :=
    fun x hx => (h₂ x hx).continuousAt.continuousWithinAt
  have hd₃ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt R₃ (f₄ x) x :=
    fun x hx => (h₄ x hx).sub_const _
  have hd₂ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt R₂ (R₃ x) x := by
    intro x hx
    have hbase : HasDerivAt (fun t : ℝ => t - m) 1 x := by
      simpa using (hasDerivAt_id x).sub_const m
    have hterm := hbase.mul_const (f₃ m)
    have h := ((h₃ x hx).sub_const (f₂ m)).sub hterm
    refine h.congr_deriv ?_
    simp only [hR₃]
    ring
  have hd₁ : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt R₁ (R₂ x) x := by
    intro x hx
    have hbase : HasDerivAt (fun t : ℝ => t - m) 1 x := by
      simpa using (hasDerivAt_id x).sub_const m
    have hterm1 := hbase.mul_const (f₂ m)
    have hterm2 : HasDerivAt (fun t : ℝ => (t - m) ^ 2 / 2 * f₃ m) ((x - m) * f₃ m) x := by
      have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 2) (2 * (x - m)) x := by
        refine (hbase.pow 2).congr_deriv ?_
        simp
      have h := (hpow.div_const 2).mul_const (f₃ m)
      refine h.congr_deriv ?_
      ring
    have h := (((h₂ x hx).sub_const (f₁ m)).sub hterm1).sub hterm2
    refine h.congr_deriv ?_
    simp only [hR₂]
    ring
  have hd : ∀ x ∈ Icc (m - h) (m + h), HasDerivAt R (R₁ x) x := by
    intro x hx
    have hbase : HasDerivAt (fun t : ℝ => t - m) 1 x := by
      simpa using (hasDerivAt_id x).sub_const m
    have hterm1 := hbase.mul_const (f₁ m)
    have hterm2 : HasDerivAt (fun t : ℝ => (t - m) ^ 2 / 2 * f₂ m) ((x - m) * f₂ m) x := by
      have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 2) (2 * (x - m)) x := by
        refine (hbase.pow 2).congr_deriv ?_
        simp
      have h := (hpow.div_const 2).mul_const (f₂ m)
      refine h.congr_deriv ?_
      ring
    have hterm3 : HasDerivAt (fun t : ℝ => (t - m) ^ 3 / 6 * f₃ m)
        ((x - m) ^ 2 / 2 * f₃ m) x := by
      have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 3) (3 * (x - m) ^ 2) x := by
        refine (hbase.pow 3).congr_deriv ?_
        simp
      have h := (hpow.div_const 6).mul_const (f₃ m)
      refine h.congr_deriv ?_
      ring
    have h := ((((h₁ x hx).sub_const (f m)).sub hterm1).sub hterm2).sub hterm3
    refine h.congr_deriv ?_
    simp only [hR₁]
    ring
  -- Remainder bounds.
  have hcontR₃ : ContinuousOn R₃ (Icc (m - h) (m + h)) :=
    hcont₃.sub continuousOn_const
  have hcontR₂ : ContinuousOn R₂ (Icc (m - h) (m + h)) := by
    rw [hR₂]
    exact (hcont₂.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  have hcontR₁ : ContinuousOn R₁ (Icc (m - h) (m + h)) := by
    rw [hR₁]
    exact ((hcont₁.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).sub
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2 |>.mul continuousOn_const)
  have hcontR : ContinuousOn R (Icc (m - h) (m + h)) := by
    have hcont : ContinuousOn f (Icc (m - h) (m + h)) :=
      fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
    rw [hR]
    exact (((hcont.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).sub
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2 |>.mul
        continuousOn_const)).sub
      (((continuousOn_id.sub continuousOn_const).pow 3).div_const 6 |>.mul continuousOn_const)
  have hb₃ : ∀ x ∈ Icc (m - h) (m + h), |R₃ x| ≤ M * |x - m| := by
    intro x hx
    have hm_mem : m ∈ Icc (m - h) (m + h) := ⟨by linarith, by linarith⟩
    have h := (convex_Icc (m - h) (m + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hd₃ y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hM y hy) hx hm_mem
    have hRm : R₃ m = 0 := by simp [hR₃]
    rw [hRm, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm m x] at h
    exact h
  have hb₂ : ∀ x ∈ Icc (m - h) (m + h), |R₂ x| ≤ M * |x - m| ^ 2 / 2 := by
    intro x hx
    have h := abs_le_of_hasDerivAt_bound hh.le (c := 1) (k := 1) hd₂ hcontR₃
      (by simp [hR₂]) (fun t ht => by simpa using hb₃ t ht) hx
    refine le_trans h (le_of_eq ?_)
    ring
  have hb₁ : ∀ x ∈ Icc (m - h) (m + h), |R₁ x| ≤ M * |x - m| ^ 3 / 6 := by
    intro x hx
    have h := abs_le_of_hasDerivAt_bound hh.le (c := 1 / 2) (k := 2) hd₁ hcontR₂
      (by simp [hR₁]) (fun t ht => le_trans (hb₂ t ht) (le_of_eq (by ring))) hx
    refine le_trans h (le_of_eq ?_)
    ring
  have hb : ∀ x ∈ Icc (m - h) (m + h), |R x| ≤ M * |x - m| ^ 4 / 24 := by
    intro x hx
    have h := abs_le_of_hasDerivAt_bound hh.le (c := 1 / 6) (k := 3) hd hcontR₁
      (by simp [hR]) (fun t ht => le_trans (hb₁ t ht) (le_of_eq (by ring))) hx
    refine le_trans h (le_of_eq ?_)
    ring
  -- The polynomial part integrates to the Simpson combination of its values.
  have hpoly_int : ∫ x in (m - h)..(m + h),
        (f m + (x - m) * f₁ m + (x - m) ^ 2 / 2 * f₂ m + (x - m) ^ 3 / 6 * f₃ m)
      = 2 * h * f m + h ^ 3 / 3 * f₂ m := by
    have hderiv : ∀ y ∈ uIcc (m - h) (m + h),
        HasDerivAt (fun t => (t - m) * f m + (t - m) ^ 2 / 2 * f₁ m
            + (t - m) ^ 3 / 6 * f₂ m + (t - m) ^ 4 / 24 * f₃ m)
          (f m + (y - m) * f₁ m + (y - m) ^ 2 / 2 * f₂ m + (y - m) ^ 3 / 6 * f₃ m) y := by
      intro y _
      have hbase : HasDerivAt (fun t : ℝ => t - m) 1 y := by
        simpa using (hasDerivAt_id y).sub_const m
      have ht1 := hbase.mul_const (f m)
      have ht2 : HasDerivAt (fun t : ℝ => (t - m) ^ 2 / 2 * f₁ m) ((y - m) * f₁ m) y := by
        have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 2) (2 * (y - m)) y := by
          refine (hbase.pow 2).congr_deriv ?_
          simp
        have h := (hpow.div_const 2).mul_const (f₁ m)
        refine h.congr_deriv ?_
        ring
      have ht3 : HasDerivAt (fun t : ℝ => (t - m) ^ 3 / 6 * f₂ m)
          ((y - m) ^ 2 / 2 * f₂ m) y := by
        have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 3) (3 * (y - m) ^ 2) y := by
          refine (hbase.pow 3).congr_deriv ?_
          simp
        have h := (hpow.div_const 6).mul_const (f₂ m)
        refine h.congr_deriv ?_
        ring
      have ht4 : HasDerivAt (fun t : ℝ => (t - m) ^ 4 / 24 * f₃ m)
          ((y - m) ^ 3 / 6 * f₃ m) y := by
        have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 4) (4 * (y - m) ^ 3) y := by
          refine (hbase.pow 4).congr_deriv ?_
          simp
        have h := (hpow.div_const 24).mul_const (f₃ m)
        refine h.congr_deriv ?_
        ring
      have h := ((ht1.add ht2).add ht3).add ht4
      refine h.congr_deriv ?_
      ring
    have hint : IntervalIntegrable
        (fun x => f m + (x - m) * f₁ m + (x - m) ^ 2 / 2 * f₂ m + (x - m) ^ 3 / 6 * f₃ m)
        volume (m - h) (m + h) :=
      (by fun_prop : Continuous fun x =>
        f m + (x - m) * f₁ m + (x - m) ^ 2 / 2 * f₂ m
          + (x - m) ^ 3 / 6 * f₃ m).intervalIntegrable (m - h) (m + h)
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    show ((m + h - m) * f m + (m + h - m) ^ 2 / 2 * f₁ m + (m + h - m) ^ 3 / 6 * f₂ m
        + (m + h - m) ^ 4 / 24 * f₃ m)
      - ((m - h - m) * f m + (m - h - m) ^ 2 / 2 * f₁ m + (m - h - m) ^ 3 / 6 * f₂ m
        + (m - h - m) ^ 4 / 24 * f₃ m) = _
    ring
  have hsplit : ∫ x in (m - h)..(m + h), f x
      = (2 * h * f m + h ^ 3 / 3 * f₂ m) + ∫ x in (m - h)..(m + h), R x := by
    rw [← hpoly_int, ← intervalIntegral.integral_add]
    · refine integral_congr fun x _ => ?_
      simp only [hR]
      ring
    · exact (by fun_prop : Continuous fun x =>
        f m + (x - m) * f₁ m + (x - m) ^ 2 / 2 * f₂ m
          + (x - m) ^ 3 / 6 * f₃ m).intervalIntegrable (m - h) (m + h)
    · exact hcontR.intervalIntegrable_of_Icc (by linarith)
  have hRint : |∫ x in (m - h)..(m + h), R x| ≤ M * h ^ 5 / 60 := by
    have hbound' : ∀ᵐ t : ℝ, t ∈ Ioc (m - h) (m + h) → ‖R t‖ ≤ M * (t - m) ^ 4 / 24 := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have htIcc : t ∈ Icc (m - h) (m + h) := ⟨ht.1.le, ht.2⟩
      have h1 := hb t htIcc
      rw [Real.norm_eq_abs]
      refine le_trans h1 ?_
      have hpow : |t - m| ^ 4 = (t - m) ^ 4 := by
        rw [← abs_pow]
        exact abs_of_nonneg (by positivity)
      rw [hpow]
    have hint : IntervalIntegrable (fun t => M * (t - m) ^ 4 / 24) volume (m - h) (m + h) :=
      (by fun_prop : Continuous fun t => M * (t - m) ^ 4 / 24).intervalIntegrable (m - h) (m + h)
    have hInt : ∫ t in (m - h)..(m + h), M * (t - m) ^ 4 / 24 = M * h ^ 5 / 60 := by
      have h1 := integral_comp_sub_right (fun x => M * x ^ 4 / 24) m (a := m - h) (b := m + h)
      rw [show m - h - m = -h by ring, show m + h - m = h by ring] at h1
      rw [h1, show (fun x : ℝ => M * x ^ 4 / 24) = fun x => (M / 24) * x ^ 4
        from funext fun x => by ring, intervalIntegral.integral_const_mul, integral_pow]
      ring
    calc |∫ x in (m - h)..(m + h), R x| = ‖∫ x in (m - h)..(m + h), R x‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ∫ t in (m - h)..(m + h), M * (t - m) ^ 4 / 24 :=
          norm_integral_le_of_norm_le (by linarith) hbound' hint
      _ = M * h ^ 5 / 60 := hInt
  have hRends : |R (m - h)| ≤ M * h ^ 4 / 24 ∧ |R (m + h)| ≤ M * h ^ 4 / 24 := by
    constructor
    · have h1 := hb (m - h) ⟨le_rfl, by linarith⟩
      have habs : |m - h - m| = h := by
        rw [show m - h - m = -h by ring, abs_neg, abs_of_pos hh]
      rwa [habs] at h1
    · have h1 := hb (m + h) ⟨by linarith, le_rfl⟩
      have habs : |m + h - m| = h := by
        rw [show m + h - m = h by ring, abs_of_pos hh]
      rwa [habs] at h1
  have hcombo : (h / 3) * (f (m - h) + 4 * f m + f (m + h))
      = (2 * h * f m + h ^ 3 / 3 * f₂ m) + (h / 3) * (R (m - h) + R (m + h)) := by
    simp only [hR]
    ring
  rw [hsplit, hcombo]
  have hfin : |(2 * h * f m + h ^ 3 / 3 * f₂ m) + (∫ x in (m - h)..(m + h), R x)
        - ((2 * h * f m + h ^ 3 / 3 * f₂ m) + (h / 3) * (R (m - h) + R (m + h)))|
      = |(∫ x in (m - h)..(m + h), R x) - (h / 3) * (R (m - h) + R (m + h))| := by
    congr 1
    ring
  rw [hfin]
  calc |(∫ x in (m - h)..(m + h), R x) - (h / 3) * (R (m - h) + R (m + h))|
      ≤ |∫ x in (m - h)..(m + h), R x| + |(h / 3) * (R (m - h) + R (m + h))| :=
        abs_sub _ _
    _ ≤ M * h ^ 5 / 60 + (h / 3) * (M * h ^ 4 / 24 + M * h ^ 4 / 24) := by
        refine add_le_add hRint ?_
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < h / 3)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans (abs_add_le _ _) (add_le_add hRends.1 hRends.2)
    _ = 2 * M * h ^ 5 / 45 := by ring

/-- **Composite Simpson's rule with certified error.** `N` panels of width `w` starting
at `a`; if `|f₄| ≤ M` on the whole interval, the error is at most `N * M * w ^ 5 / 720`. -/
theorem simpson_composite_error_le {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {a w M : ℝ} (hw : 0 < w) :
    ∀ N : ℕ, (∀ x ∈ Icc a (a + N * w), HasDerivAt f (f₁ x) x) →
      (∀ x ∈ Icc a (a + N * w), HasDerivAt f₁ (f₂ x) x) →
      (∀ x ∈ Icc a (a + N * w), HasDerivAt f₂ (f₃ x) x) →
      (∀ x ∈ Icc a (a + N * w), HasDerivAt f₃ (f₄ x) x) →
      (∀ x ∈ Icc a (a + N * w), |f₄ x| ≤ M) →
      |(∫ x in a..(a + N * w), f x)
        - (w / 6) * ∑ i ∈ Finset.range N,
            (f (a + i * w) + 4 * f (a + i * w + w / 2) + f (a + (i + 1) * w))|
        ≤ N * M * w ^ 5 / 720 := by
  intro N
  induction N with
  | zero =>
    intro _ _ _ _ _
    simp
  | succ N ih =>
    intro h₁ h₂ h₃ h₄ hM
    rw [Nat.cast_add, Nat.cast_one] at h₁ h₂ h₃ h₄ hM ⊢
    have heq : a + ((N : ℝ) + 1) * w = a + N * w + w := by ring
    rw [heq] at h₁ h₂ h₃ h₄ hM ⊢
    have hNw : (0:ℝ) ≤ N * w := by positivity
    have hsub : Icc a (a + N * w) ⊆ Icc a (a + N * w + w) :=
      Icc_subset_Icc le_rfl (by linarith [hw.le])
    have hM' : ∀ x ∈ Icc a (a + N * w), |f₄ x| ≤ M :=
      fun x hx => hM x (hsub hx)
    have ih' := ih (fun x hx => h₁ x (hsub hx)) (fun x hx => h₂ x (hsub hx))
      (fun x hx => h₃ x (hsub hx)) (fun x hx => h₄ x (hsub hx)) hM'
    have hpanel : |(∫ x in (a + N * w)..(a + N * w + w), f x)
          - ((w / 2) / 3) * (f (a + N * w) + 4 * f (a + N * w + w / 2)
            + f (a + N * w + w))|
        ≤ M * w ^ 5 / 720 := by
      have hmid : a + N * w + w / 2 - w / 2 = a + N * w := by ring
      have hmid2 : a + N * w + w / 2 + w / 2 = a + N * w + w := by ring
      have hmem : ∀ x ∈ Icc (a + N * w + w / 2 - w / 2) (a + N * w + w / 2 + w / 2),
          x ∈ Icc a (a + N * w + w) := by
        intro x hx
        rw [hmid, hmid2] at hx
        exact ⟨by linarith [hx.1, hNw], hx.2⟩
      have h := simpson_error_le (m := a + N * w + w / 2) (h := w / 2) (by positivity)
        (fun x hx => h₁ x (hmem x hx)) (fun x hx => h₂ x (hmem x hx))
        (fun x hx => h₃ x (hmem x hx)) (fun x hx => h₄ x (hmem x hx))
        (fun x hx => hM x (hmem x hx))
      rw [hmid, hmid2] at h
      refine le_trans h (le_of_eq ?_)
      ring
    have hIntSplit : ∫ x in a..(a + N * w + w), f x
        = (∫ x in a..(a + N * w), f x) + ∫ x in (a + N * w)..(a + N * w + w), f x := by
      have hcont : ContinuousOn f (Icc a (a + N * w + w)) :=
        fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
      rw [integral_add_adjacent_intervals
        ((hcont.mono hsub).intervalIntegrable_of_Icc (by linarith [hNw]))
        ((hcont.mono (Icc_subset_Icc (by linarith [hNw]) le_rfl)).intervalIntegrable_of_Icc
          (by linarith [hw.le]))]
    rw [Finset.sum_range_succ, hIntSplit, heq]
    have hdecomp : (∫ x in a..(a + N * w), f x)
          + (∫ x in (a + N * w)..(a + N * w + w), f x)
          - (w / 6) * ((∑ i ∈ Finset.range N,
              (f (a + i * w) + 4 * f (a + i * w + w / 2) + f (a + (i + 1) * w)))
            + (f (a + N * w) + 4 * f (a + N * w + w / 2) + f (a + N * w + w)))
        = ((∫ x in a..(a + N * w), f x)
            - (w / 6) * ∑ i ∈ Finset.range N,
              (f (a + i * w) + 4 * f (a + i * w + w / 2) + f (a + (i + 1) * w)))
          + ((∫ x in (a + N * w)..(a + N * w + w), f x)
            - ((w / 2) / 3) * (f (a + N * w) + 4 * f (a + N * w + w / 2)
              + f (a + N * w + w))) := by ring
    rw [hdecomp]
    calc |((∫ x in a..(a + N * w), f x)
            - (w / 6) * ∑ i ∈ Finset.range N,
              (f (a + i * w) + 4 * f (a + i * w + w / 2) + f (a + (i + 1) * w)))
          + ((∫ x in (a + N * w)..(a + N * w + w), f x)
            - ((w / 2) / 3) * (f (a + N * w) + 4 * f (a + N * w + w / 2)
              + f (a + N * w + w)))|
        ≤ N * M * w ^ 5 / 720 + M * w ^ 5 / 720 :=
          le_trans (abs_add_le _ _) (add_le_add ih' hpanel)
      _ = ((N : ℝ) + 1) * M * w ^ 5 / 720 := by ring

end GppSimpson

#print axioms GppSimpson.simpson_error_le
#print axioms GppSimpson.simpson_composite_error_le
