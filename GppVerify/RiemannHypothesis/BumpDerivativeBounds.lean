/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.WindowCrossing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Derivative bounds for Flint's bump

Certified bounds on the derivatives of `bumpProfile u = exp (-1 / (1 - u ^ 2))` and of
the moment integrands `bumpProfile u * u ^ (2 * k)`, for the Simpson enclosures of the
window-class crossing (`WindowCrossing`). The derivative functions are explicit:
`bumpDeriv j u = bumpProfile u * P_j u / (1 - u ^ 2) ^ (2 * j)` with polynomial `P_j`,
and the bounds come from `|P_j u| ≤ C_j` on `[0, 1)` (Bernstein coefficients for
`j = 3, 4`) together with `s ^ m * exp (-s) ≤ (10 * m / 27) ^ m` at `s = 1 / (1 - u ^ 2)`.
-/

open Set GppWindowCrossing

namespace GppBump

/-- `s ^ m * exp (-s) ≤ (10 * m / 27) ^ m` for `s ≥ 0`: the maximum of `s ^ m * exp (-s)`
is `m ^ m * exp (-m)`, and `exp (-1) ≤ 10 / 27`. -/
theorem pow_mul_exp_neg_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ m * Real.exp (-s) ≤ (10 * m / 27) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_div, pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : s / m ≤ Real.exp (s / m - 1) := by
      have h := Real.add_one_le_exp (s / m - 1)
      linarith
    have h2 : (s / m) ^ m ≤ Real.exp (s - m) := by
      have e : Real.exp (s - m) = (Real.exp (s / m - 1)) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [e]
      exact pow_le_pow_left₀ (by positivity) h1 m
    have h3 : Real.exp (-(m : ℝ)) ≤ (10 / 27) ^ m := by
      have hexp : (27 / 10 : ℝ) ^ m ≤ Real.exp m := by
        have e : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
          rw [← Real.exp_nat_mul]
          simp
        rw [e]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m
      rw [Real.exp_neg]
      calc (Real.exp m)⁻¹ ≤ ((27 / 10 : ℝ) ^ m)⁻¹ :=
            inv_anti₀ (by positivity) hexp
        _ = (10 / 27) ^ m := by rw [← inv_pow]; norm_num
    have h4 : (s / m) ^ m * Real.exp (-(s - m)) ≤ 1 := by
      have h5 : Real.exp (s - m) * Real.exp (-(s - m)) = 1 := by
        rw [← Real.exp_add]
        simp
      calc (s / m) ^ m * Real.exp (-(s - m))
          ≤ Real.exp (s - m) * Real.exp (-(s - m)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = 1 := h5
    have hsplit : s ^ m * Real.exp (-s)
        = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) * ((s / m) ^ m * Real.exp (-(s - m))) := by
      have e : Real.exp (-s) = Real.exp (-(m : ℝ)) * Real.exp (-(s - m)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [div_pow, e]
      field_simp [hmR.ne']
    rw [hsplit]
    have h6 : (m : ℝ) ^ m * Real.exp (-(m : ℝ)) * ((s / m) ^ m * Real.exp (-(s - m)))
        ≤ (m : ℝ) ^ m * (10 / 27) ^ m * 1 := by
      refine mul_le_mul ?_ h4 (by positivity) ?_
      · exact mul_le_mul_of_nonneg_left h3 (by positivity)
      · exact mul_nonneg (by positivity) (by positivity)
    refine le_trans h6 (le_of_eq ?_)
    rw [mul_one, ← mul_pow]
    congr 1
    ring

/-- On `(-1, 1)` the bump is the exponential of `-1 / (1 - u ^ 2)`. -/
theorem bumpProfile_eq_exp {u : ℝ} (hu : |u| < 1) :
    bumpProfile u = Real.exp (-(1 - u ^ 2)⁻¹) := by
  have h1 : u ^ 2 < 1 := by
    have h2 : |u| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg u) hu two_ne_zero
    rwa [sq_abs] at h2
  unfold bumpProfile expNegInvGlue
  rw [if_neg (by linarith [h1] : ¬ (1 - u ^ 2) ≤ 0)]

theorem bumpProfile_le : ∀ u : ℝ, bumpProfile u ≤ 10 / 27 := by
  intro u
  by_cases h : u ^ 2 < 1
  · have hu : |u| < 1 := (sq_lt_one_iff_abs_lt_one u).mp h
    rw [bumpProfile_eq_exp hu]
    have hs : (1 : ℝ) ≤ (1 - u ^ 2)⁻¹ :=
      (one_le_inv₀ (by linarith [h] : (0 : ℝ) < 1 - u ^ 2)).mpr (by nlinarith [sq_nonneg u])
    have hexp : Real.exp (-(1 - u ^ 2)⁻¹) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith [hs])
    refine le_trans hexp ?_
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (27 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 10 / 27 := by norm_num
  · have h0 : bumpProfile u = 0 :=
      expNegInvGlue.zero_of_nonpos (by linarith [le_of_not_gt h])
    rw [h0]
    norm_num

/-- The derivative functions of the bump: `bumpDeriv j u = bumpProfile u * P_j u /
(1 - u ^ 2) ^ (2 * j)` for `j ≤ 4`, with `P_0 = 1`, `P_1 = -2u`, `P_2 = 6u^4 - 2`,
`P_3 = -24u^7 - 12u^5 + 40u^3 - 12u`, `P_4 = 120u^10 + 180u^8 - 528u^6 + 232u^4 + 24u^2
- 12`. -/
noncomputable def bumpDeriv : ℕ → ℝ → ℝ
  | 0, u => bumpProfile u
  | 1, u => bumpProfile u * (-2 * u) / (1 - u ^ 2) ^ 2
  | 2, u => bumpProfile u * (6 * u ^ 4 - 2) / (1 - u ^ 2) ^ 4
  | 3, u => bumpProfile u * (-24 * u ^ 7 - 12 * u ^ 5 + 40 * u ^ 3 - 12 * u)
      / (1 - u ^ 2) ^ 6
  | 4, u => bumpProfile u
      * (120 * u ^ 10 + 180 * u ^ 8 - 528 * u ^ 6 + 232 * u ^ 4 + 24 * u ^ 2 - 12)
      / (1 - u ^ 2) ^ 8
  | _ + 5, _ => 0

/-- One step of the derivative chain, in generic form. If `P` has derivative `P'` at
`u ∈ (-1, 1)` and `Q u = P' u * (1 - u^2)^2 + P u * (-2u + 4j*u*(1-u^2))`, then
`bumpProfile * P / (1 - u^2)^(2j)` has derivative `bumpProfile u * Q u / (1-u^2)^(2(j+1))`
at `u`. -/
theorem hasDerivAt_bump_mul_div {P P' Q : ℝ → ℝ} {j : ℕ} {u : ℝ} (hu : |u| < 1)
    (hP : HasDerivAt P (P' u) u)
    (hQ : Q u = P' u * (1 - u ^ 2) ^ 2 + P u * (-2 * u + 4 * j * u * (1 - u ^ 2))) :
    HasDerivAt (fun t => bumpProfile t * P t / (1 - t ^ 2) ^ (2 * j))
      (bumpProfile u * Q u / (1 - u ^ 2) ^ (2 * (j + 1))) u := by
  have hsq : u ^ 2 < 1 := by
    have h2 : |u| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg u) hu two_ne_zero
    rwa [sq_abs] at h2
  have hne : (1 : ℝ) - u ^ 2 ≠ 0 := by linarith [hsq]
  have heq : (fun t => bumpProfile t * P t / (1 - t ^ 2) ^ (2 * j))
      =ᶠ[nhds u] fun t => Real.exp (-(1 - t ^ 2)⁻¹) * P t / (1 - t ^ 2) ^ (2 * j) := by
    filter_upwards [Metric.ball_mem_nhds u (by linarith [hu] : (0 : ℝ) < 1 - |u|)]
      with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| < 1 := by
      have h2 : |t| ≤ |u| + |t - u| := by
        calc |t| = |u + (t - u)| := by ring_nf
          _ ≤ |u| + |t - u| := abs_add_le _ _
      linarith [h2, ht, hu, abs_sub_comm u t]
    rw [bumpProfile_eq_exp ht1]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hbase : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-2 * u) u := by
    have h := (hasDerivAt_pow 2 u).const_sub 1
    refine h.congr_deriv ?_
    simp
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(1 - t ^ 2)⁻¹))
      (Real.exp (-(1 - u ^ 2)⁻¹) * (-2 * u / (1 - u ^ 2) ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ => -(1 - t ^ 2)⁻¹) (-2 * u / (1 - u ^ 2) ^ 2) u := by
      have h := (hbase.inv hne).neg
      refine h.congr_deriv ?_
      field_simp
    have h2 := (Real.hasDerivAt_exp _).comp u h1
    refine h2.congr_deriv ?_
    field_simp
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [mul_zero, pow_zero, div_one] at hQ ⊢
    have h := hexp.mul hP
    refine h.congr_deriv ?_
    rw [hQ, bumpProfile_eq_exp hu]
    field_simp
    ring
  · have hden : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (2 * j))
        ((2 * j : ℝ) * (1 - u ^ 2) ^ (2 * j - 1) * (-2 * u)) u := by
      have h := hbase.pow (2 * j)
      refine h.congr_deriv ?_
      push_cast
      ring
    have h := (hexp.mul hP).div hden (pow_ne_zero _ hne)
    refine h.congr_deriv ?_
    have hpow : (1 - u ^ 2) ^ (2 * (j + 1)) = (1 - u ^ 2) ^ (2 * j) * (1 - u ^ 2) ^ 2 := by
      rw [← pow_add, show 2 * (j + 1) = 2 * j + 2 from by ring]
    have hpow2 : (1 - u ^ 2) ^ (2 * j) = (1 - u ^ 2) ^ (2 * j - 1) * (1 - u ^ 2) := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [Pi.mul_apply]
    rw [hQ, bumpProfile_eq_exp hu, hpow, hpow2]
    field_simp
    ring

theorem hasDerivAt_bumpDeriv_zero {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (bumpDeriv 0) (bumpDeriv 1 u) u := by
  have h := hasDerivAt_bump_mul_div (P := fun _ => 1) (P' := fun _ => 0)
    (Q := fun t => -2 * t) (j := 0) hu (hasDerivAt_const u 1) (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with t
  simp [bumpDeriv]

theorem hasDerivAt_bumpDeriv_one {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (bumpDeriv 1) (bumpDeriv 2 u) u := by
  have hP : HasDerivAt (fun t : ℝ => -2 * t) (-2) u := by
    simpa using (hasDerivAt_id u).const_mul (-2)
  have h := hasDerivAt_bump_mul_div (P := fun t => -2 * t) (P' := fun _ => -2)
    (Q := fun t => 6 * t ^ 4 - 2) (j := 1) hu hP (by ring)
  exact h

theorem hasDerivAt_bumpDeriv_two {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (bumpDeriv 2) (bumpDeriv 3 u) u := by
  have hP : HasDerivAt (fun t : ℝ => 6 * t ^ 4 - 2) (24 * u ^ 3) u := by
    have h := ((hasDerivAt_pow 4 u).const_mul 6).sub_const 2
    refine h.congr_deriv ?_
    simp
    ring
  have h := hasDerivAt_bump_mul_div (P := fun t => 6 * t ^ 4 - 2)
    (P' := fun t => 24 * t ^ 3)
    (Q := fun t => -24 * t ^ 7 - 12 * t ^ 5 + 40 * t ^ 3 - 12 * t) (j := 2) hu hP (by ring)
  exact h

theorem hasDerivAt_bumpDeriv_three {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (bumpDeriv 3) (bumpDeriv 4 u) u := by
  have hP : HasDerivAt (fun t : ℝ => -24 * t ^ 7 - 12 * t ^ 5 + 40 * t ^ 3 - 12 * t)
      (-168 * u ^ 6 - 60 * u ^ 4 + 120 * u ^ 2 - 12) u := by
    have h1 := (hasDerivAt_pow 7 u).const_mul (-24)
    have h2 := (hasDerivAt_pow 5 u).const_mul (-12)
    have h3 := (hasDerivAt_pow 3 u).const_mul 40
    have h4 : HasDerivAt (fun t : ℝ => 12 * t) 12 u := by
      simpa using (hasDerivAt_id u).const_mul 12
    have h := ((h1.add h2).add h3).sub h4
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · simp
      ring
  have h := hasDerivAt_bump_mul_div
    (P := fun t => -24 * t ^ 7 - 12 * t ^ 5 + 40 * t ^ 3 - 12 * t)
    (P' := fun t => -168 * t ^ 6 - 60 * t ^ 4 + 120 * t ^ 2 - 12)
    (Q := fun t => 120 * t ^ 10 + 180 * t ^ 8 - 528 * t ^ 6 + 232 * t ^ 4 + 24 * t ^ 2
      - 12) (j := 3) hu hP (by ring)
  exact h

/-- The derivative chain on the Simpson interval `[0, 63/64]`. -/
theorem hasDerivAt_bumpDeriv {j : ℕ} (hj : j ≤ 3) {u : ℝ} (hu : u ∈ Icc 0 (63 / 64)) :
    HasDerivAt (bumpDeriv j) (bumpDeriv (j + 1) u) u := by
  have hu1 : |u| < 1 := by
    rw [abs_of_nonneg hu.1]
    linarith [hu.2]
  interval_cases j
  · exact hasDerivAt_bumpDeriv_zero hu1
  · exact hasDerivAt_bumpDeriv_one hu1
  · exact hasDerivAt_bumpDeriv_two hu1
  · exact hasDerivAt_bumpDeriv_three hu1

/-- Generic bound: `|bumpProfile u * P u / (1 - u^2)^(2j)| ≤ C * (20j/27)^(2j)` on
`[0, 1)` when `|P u| ≤ C`. -/
theorem abs_bump_mul_div_le {P : ℝ → ℝ} {j : ℕ} {C u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hP : |P u| ≤ C) (hC : 0 ≤ C) :
    |bumpProfile u * P u / (1 - u ^ 2) ^ (2 * j)| ≤ C * (20 * j / 27) ^ (2 * j) := by
  have hu : |u| < 1 := by rwa [abs_of_nonneg hu0]
  have hpos : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [hu0, hu1, sq_nonneg u]
  set s : ℝ := (1 - u ^ 2)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hform : bumpProfile u * P u / (1 - u ^ 2) ^ (2 * j)
      = Real.exp (-s) * P u * s ^ (2 * j) := by
    rw [bumpProfile_eq_exp hu, hs, inv_pow]
    field_simp
  rw [hform, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ (2 * j))]
  calc Real.exp (-s) * |P u| * s ^ (2 * j)
      = |P u| * (s ^ (2 * j) * Real.exp (-s)) := by ring
    _ ≤ C * (20 * j / 27) ^ (2 * j) := by
        have h := pow_mul_exp_neg_le (2 * j) hs0
        push_cast at h
        refine mul_le_mul hP ?_ (by positivity) hC
        refine le_trans h (le_of_eq ?_)
        congr 2
        ring

/-- Generic bound on `[0, 1/2]`: `|bumpProfile u * P u / (1 - u^2)^(2j)| ≤
C * (10/27) * (4/3)^(2j)` when `|P u| ≤ C`. -/
theorem abs_bump_mul_div_le_half {P : ℝ → ℝ} {j : ℕ} {C u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) (hP : |P u| ≤ C) (hC : 0 ≤ C) :
    |bumpProfile u * P u / (1 - u ^ 2) ^ (2 * j)|
      ≤ C * (10 / 27) * (4 / 3) ^ (2 * j) := by
  have hu : |u| < 1 := by
    rw [abs_of_nonneg hu0]
    linarith [hu1]
  have hpos : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [hu0, hu1, sq_nonneg u]
  set s : ℝ := (1 - u ^ 2)⁻¹ with hs
  have hs1 : (1 : ℝ) ≤ s :=
    (one_le_inv₀ hpos).mpr (by nlinarith [sq_nonneg u])
  have hs2 : s ≤ 4 / 3 := by
    rw [hs]
    calc (1 - u ^ 2)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by nlinarith [hu0, hu1])
      _ = 4 / 3 := by norm_num
  have hform : bumpProfile u * P u / (1 - u ^ 2) ^ (2 * j)
      = Real.exp (-s) * P u * s ^ (2 * j) := by
    rw [bumpProfile_eq_exp hu, hs, inv_pow]
    field_simp
  rw [hform, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ (2 * j))]
  have hexp : Real.exp (-s) ≤ 10 / 27 := by
    refine le_trans (Real.exp_le_exp.mpr (by linarith [hs1] : -s ≤ -1)) ?_
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (27 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 10 / 27 := by norm_num
  have hpow : s ^ (2 * j) ≤ (4 / 3) ^ (2 * j) :=
    pow_le_pow_left₀ (by linarith [hs1]) hs2 _
  calc Real.exp (-s) * |P u| * s ^ (2 * j)
      ≤ (10 / 27) * C * (4 / 3) ^ (2 * j) := by
        refine mul_le_mul ?_ hpow (by positivity) ?_
        · exact mul_le_mul hexp hP (abs_nonneg _) (by norm_num)
        · exact mul_nonneg (by norm_num) hC
    _ = C * (10 / 27) * (4 / 3) ^ (2 * j) := by ring

/-- Bernstein bound for `Q₃(w) = -24w^3 - 12w^2 + 40w - 12` on `[0, 1]`. -/
theorem abs_Q3_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |-24 * w ^ 3 - 12 * w ^ 2 + 40 * w - 12| ≤ 12 := by
  have h1 : (0 : ℝ) ≤ (1 - w) ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ w * (1 - w) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ w ^ 2 * (1 - w) := by positivity
  have h4 : (0 : ℝ) ≤ w ^ 3 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, h3, h4]

/-- Bernstein bound for `Q₄(w) = 120w^5 + 180w^4 - 528w^3 + 232w^2 + 24w - 12` on
`[0, 1]`. -/
theorem abs_Q4_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |120 * w ^ 5 + 180 * w ^ 4 - 528 * w ^ 3 + 232 * w ^ 2 + 24 * w - 12| ≤ 144 / 5 := by
  have h1 : (0 : ℝ) ≤ (1 - w) ^ 5 := by positivity
  have h2 : (0 : ℝ) ≤ w * (1 - w) ^ 4 := by positivity
  have h3 : (0 : ℝ) ≤ w ^ 2 * (1 - w) ^ 3 := by positivity
  have h4 : (0 : ℝ) ≤ w ^ 3 * (1 - w) ^ 2 := by positivity
  have h5 : (0 : ℝ) ≤ w ^ 4 * (1 - w) := by positivity
  have h6 : (0 : ℝ) ≤ w ^ 5 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, h3, h4, h5, h6]

/-- The fourth-derivative bound constants on `[0, 63/64]`. -/
noncomputable def bumpBound : ℕ → ℝ
  | 0 => 10 / 27
  | 1 => 2 * (20 / 27) ^ 2
  | 2 => 4 * (40 / 27) ^ 4
  | 3 => 12 * (60 / 27) ^ 6
  | 4 => (144 / 5) * (80 / 27) ^ 8
  | _ + 5 => 0

/-- The fourth-derivative bound constants on `[0, 1/2]`. -/
noncomputable def bumpBoundHalf : ℕ → ℝ
  | 0 => 10 / 27
  | 1 => 1 * (10 / 27) * (4 / 3) ^ 2
  | 2 => 2 * (10 / 27) * (4 / 3) ^ 4
  | 3 => 6 * (10 / 27) * (4 / 3) ^ 6
  | 4 => (208 / 5) * (10 / 27) * (4 / 3) ^ 8
  | _ + 5 => 0

theorem bumpBound_nonneg {j : ℕ} (hj : j ≤ 4) : 0 ≤ bumpBound j := by
  interval_cases j <;> norm_num [bumpBound]

theorem bumpBoundHalf_nonneg {j : ℕ} (hj : j ≤ 4) : 0 ≤ bumpBoundHalf j := by
  interval_cases j <;> norm_num [bumpBoundHalf]

theorem abs_bumpDeriv_le {j : ℕ} (hj : j ≤ 4) {u : ℝ} (hu : u ∈ Icc 0 (63 / 64)) :
    |bumpDeriv j u| ≤ bumpBound j := by
  have hu1 : u < 1 := by linarith [hu.2]
  interval_cases j
  · show |bumpProfile u| ≤ 10 / 27
    rw [abs_of_nonneg (bumpProfile_nonneg u)]
    exact bumpProfile_le u
  · have hP : |-2 * u| ≤ 2 := by
      have h : |(-2 : ℝ) * u| = 2 * u := by
        rw [abs_mul, abs_of_nonneg hu.1]
        norm_num
      rw [h]
      linarith [hu.2]
    refine le_trans (abs_bump_mul_div_le (P := fun t => -2 * t) (j := 1) (C := 2) hu.1 hu1 hP (by norm_num)) (le_of_eq ?_)
    norm_num [bumpBound]
  · have hP : |6 * u ^ 4 - 2| ≤ 4 := by
      have h4 : u ^ 4 ≤ 1 := pow_le_one₀ hu.1 hu1.le
      rw [abs_le]
      constructor <;> nlinarith [h4, pow_nonneg hu.1 4]
    refine le_trans (abs_bump_mul_div_le (P := fun t => 6 * t ^ 4 - 2) (j := 2) (C := 4) hu.1 hu1 hP (by norm_num)) (le_of_eq ?_)
    norm_num [bumpBound]
  · have hP : |-24 * u ^ 7 - 12 * u ^ 5 + 40 * u ^ 3 - 12 * u| ≤ 12 := by
      have hfact : -24 * u ^ 7 - 12 * u ^ 5 + 40 * u ^ 3 - 12 * u
          = u * (-24 * (u ^ 2) ^ 3 - 12 * (u ^ 2) ^ 2 + 40 * u ^ 2 - 12) := by ring
      rw [hfact, abs_mul, abs_of_nonneg hu.1]
      have hQ := abs_Q3_le (sq_nonneg u) (by nlinarith [hu.1, hu.2])
      calc u * |-24 * (u ^ 2) ^ 3 - 12 * (u ^ 2) ^ 2 + 40 * u ^ 2 - 12|
          ≤ 1 * 12 := mul_le_mul hu1.le hQ (abs_nonneg _) (by norm_num)
        _ = 12 := one_mul 12
    refine le_trans (abs_bump_mul_div_le (P := fun t => -24 * t ^ 7 - 12 * t ^ 5 + 40 * t ^ 3 - 12 * t) (j := 3) (C := 12) hu.1 hu1 hP (by norm_num)) (le_of_eq ?_)
    norm_num [bumpBound]
  · have hP : |120 * u ^ 10 + 180 * u ^ 8 - 528 * u ^ 6 + 232 * u ^ 4 + 24 * u ^ 2 - 12|
        ≤ 144 / 5 := by
      have hfact : 120 * u ^ 10 + 180 * u ^ 8 - 528 * u ^ 6 + 232 * u ^ 4 + 24 * u ^ 2
            - 12
          = 120 * (u ^ 2) ^ 5 + 180 * (u ^ 2) ^ 4 - 528 * (u ^ 2) ^ 3
            + 232 * (u ^ 2) ^ 2 + 24 * u ^ 2 - 12 := by ring
      rw [hfact]
      exact abs_Q4_le (sq_nonneg u) (by nlinarith [hu.1, hu.2])
    refine le_trans (abs_bump_mul_div_le (P := fun t => 120 * t ^ 10 + 180 * t ^ 8 - 528 * t ^ 6 + 232 * t ^ 4 + 24 * t ^ 2 - 12) (j := 4) (C := 144 / 5) hu.1 hu1 hP (by norm_num))
      (le_of_eq ?_)
    norm_num [bumpBound]

theorem abs_bumpDeriv_le_half {j : ℕ} (hj : j ≤ 4) {u : ℝ} (hu : u ∈ Icc 0 (1 / 2)) :
    |bumpDeriv j u| ≤ bumpBoundHalf j := by
  interval_cases j
  · show |bumpProfile u| ≤ 10 / 27
    rw [abs_of_nonneg (bumpProfile_nonneg u)]
    exact bumpProfile_le u
  · have hP : |-2 * u| ≤ 1 := by
      have h : |(-2 : ℝ) * u| = 2 * u := by
        rw [abs_mul, abs_of_nonneg hu.1]
        norm_num
      rw [h]
      linarith [hu.2]
    refine le_trans (abs_bump_mul_div_le_half (P := fun t => -2 * t) (j := 1) (C := 1) hu.1 hu.2 hP (by norm_num))
      (le_of_eq ?_)
    norm_num [bumpBoundHalf]
  · have hP : |6 * u ^ 4 - 2| ≤ 2 := by
      have h4 : u ^ 4 ≤ 1 / 16 := by
        have h := pow_le_pow_left₀ hu.1 hu.2 4
        norm_num at h
        exact h
      rw [abs_le]
      constructor <;> nlinarith [h4, pow_nonneg hu.1 4]
    refine le_trans (abs_bump_mul_div_le_half (P := fun t => 6 * t ^ 4 - 2) (j := 2) (C := 2) hu.1 hu.2 hP (by norm_num))
      (le_of_eq ?_)
    norm_num [bumpBoundHalf]
  · have hP : |-24 * u ^ 7 - 12 * u ^ 5 + 40 * u ^ 3 - 12 * u| ≤ 6 := by
      have hfact : -24 * u ^ 7 - 12 * u ^ 5 + 40 * u ^ 3 - 12 * u
          = u * (-24 * (u ^ 2) ^ 3 - 12 * (u ^ 2) ^ 2 + 40 * u ^ 2 - 12) := by ring
      rw [hfact, abs_mul, abs_of_nonneg hu.1]
      have hQ := abs_Q3_le (sq_nonneg u) (by nlinarith [hu.1, hu.2])
      calc u * |-24 * (u ^ 2) ^ 3 - 12 * (u ^ 2) ^ 2 + 40 * u ^ 2 - 12|
          ≤ (1 / 2) * 12 := mul_le_mul hu.2 hQ (abs_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    refine le_trans (abs_bump_mul_div_le_half (P := fun t => -24 * t ^ 7 - 12 * t ^ 5 + 40 * t ^ 3 - 12 * t) (j := 3) (C := 6) hu.1 hu.2 hP (by norm_num))
      (le_of_eq ?_)
    norm_num [bumpBoundHalf]
  · have hP : |120 * u ^ 10 + 180 * u ^ 8 - 528 * u ^ 6 + 232 * u ^ 4 + 24 * u ^ 2 - 12|
        ≤ 208 / 5 := by
      rw [abs_le]
      have h2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
      have h4 : u ^ 4 ≤ 1 / 16 := by nlinarith [hu.1, hu.2, sq_nonneg u, h2]
      have h6 : u ^ 6 ≤ 1 / 64 := by nlinarith [hu.1, hu.2, h2, h4, sq_nonneg u]
      have h8 : u ^ 8 ≤ 1 / 256 := by nlinarith [hu.1, hu.2, h4, sq_nonneg (u ^ 2)]
      have h10 : u ^ 10 ≤ 1 / 1024 := by nlinarith [hu.1, hu.2, h4, h6, sq_nonneg u]
      constructor <;> nlinarith [hu.1, hu.2, h2, h4, h6, h8, h10, pow_nonneg hu.1 2,
        pow_nonneg hu.1 4, pow_nonneg hu.1 6, pow_nonneg hu.1 8, pow_nonneg hu.1 10]
    refine le_trans (abs_bump_mul_div_le_half (P := fun t => 120 * t ^ 10 + 180 * t ^ 8 - 528 * t ^ 6 + 232 * t ^ 4 + 24 * t ^ 2 - 12) (j := 4) (C := 208 / 5) hu.1 hu.2 hP (by norm_num))
      (le_of_eq ?_)
    norm_num [bumpBoundHalf]

/-- Derivative of the polynomial factor: `d/du [d_m * u^(2k-m)] = d_{m+1} * u^(2k-(m+1))`
with `d_m = (2k).descFactorial m`, valid for all `k, m` (the descending factorial
vanishes past `2k`). -/
theorem hasDerivAt_descFactorial_mul_pow (k m : ℕ) (u : ℝ) :
    HasDerivAt (fun t => ((2 * k).descFactorial m : ℝ) * t ^ (2 * k - m))
      (((2 * k).descFactorial (m + 1) : ℝ) * u ^ (2 * k - (m + 1))) u := by
  have h := (hasDerivAt_pow (2 * k - m) u).const_mul ((2 * k).descFactorial m : ℝ)
  refine h.congr_deriv ?_
  rcases lt_or_ge m (2 * k) with hm | hm
  · have hsucc : (2 * k).descFactorial (m + 1)
        = (2 * k - m) * (2 * k).descFactorial m := Nat.descFactorial_succ _ _
    rw [hsucc]
    push_cast [Nat.cast_sub (by omega : m ≤ 2 * k)]
    have hexp : 2 * k - m - 1 = 2 * k - (m + 1) := by omega
    rw [hexp]
    ring
  · have hd1 : (2 * k).descFactorial (m + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd1]
    simp only [Nat.cast_zero, zero_mul]
    rcases eq_or_lt_of_le hm with rfl | hm'
    · simp
    · have hd0 : (2 * k).descFactorial m = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hd0]
      simp

/-- The derivative functions of the moment integrand `bumpProfile u * u ^ (2 * k)`,
Leibniz form with descending-factorial coefficients. -/
noncomputable def bumpMomentDeriv (k : ℕ) : ℕ → ℝ → ℝ
  | 0, u => bumpDeriv 0 u * u ^ (2 * k)
  | 1, u => bumpDeriv 1 u * u ^ (2 * k)
      + bumpDeriv 0 u * (((2 * k).descFactorial 1 : ℝ) * u ^ (2 * k - 1))
  | 2, u => bumpDeriv 2 u * u ^ (2 * k)
      + 2 * (bumpDeriv 1 u * (((2 * k).descFactorial 1 : ℝ) * u ^ (2 * k - 1)))
      + bumpDeriv 0 u * (((2 * k).descFactorial 2 : ℝ) * u ^ (2 * k - 2))
  | 3, u => bumpDeriv 3 u * u ^ (2 * k)
      + 3 * (bumpDeriv 2 u * (((2 * k).descFactorial 1 : ℝ) * u ^ (2 * k - 1)))
      + 3 * (bumpDeriv 1 u * (((2 * k).descFactorial 2 : ℝ) * u ^ (2 * k - 2)))
      + bumpDeriv 0 u * (((2 * k).descFactorial 3 : ℝ) * u ^ (2 * k - 3))
  | 4, u => bumpDeriv 4 u * u ^ (2 * k)
      + 4 * (bumpDeriv 3 u * (((2 * k).descFactorial 1 : ℝ) * u ^ (2 * k - 1)))
      + 6 * (bumpDeriv 2 u * (((2 * k).descFactorial 2 : ℝ) * u ^ (2 * k - 2)))
      + 4 * (bumpDeriv 1 u * (((2 * k).descFactorial 3 : ℝ) * u ^ (2 * k - 3)))
      + bumpDeriv 0 u * (((2 * k).descFactorial 4 : ℝ) * u ^ (2 * k - 4))
  | _ + 5, _ => 0

/-- One Leibniz term's derivative. -/
theorem hasDerivAt_bumpDeriv_mul_desc {j k m : ℕ} (hj : j ≤ 3) {u : ℝ}
    (hu : u ∈ Icc 0 (63 / 64)) :
    HasDerivAt (fun t => bumpDeriv j t * (((2 * k).descFactorial m : ℝ) * t ^ (2 * k - m)))
      (bumpDeriv (j + 1) u * (((2 * k).descFactorial m : ℝ) * u ^ (2 * k - m))
        + bumpDeriv j u * (((2 * k).descFactorial (m + 1) : ℝ) * u ^ (2 * k - (m + 1)))) u :=
  (hasDerivAt_bumpDeriv hj hu).mul (hasDerivAt_descFactorial_mul_pow k m u)

theorem hasDerivAt_bumpMomentDeriv {k j : ℕ} (hj : j ≤ 3) {u : ℝ}
    (hu : u ∈ Icc 0 (63 / 64)) :
    HasDerivAt (bumpMomentDeriv k j) (bumpMomentDeriv k (j + 1) u) u := by
  have h0 : HasDerivAt (fun t => bumpDeriv 0 t * t ^ (2 * k))
      (bumpDeriv 1 u * u ^ (2 * k)
        + bumpDeriv 0 u * (((2 * k).descFactorial 1 : ℝ) * u ^ (2 * k - 1))) u := by
    have h := hasDerivAt_bumpDeriv_mul_desc (j := 0) (k := k) (m := 0) (by norm_num) hu
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t
      simp
    · simp
  interval_cases j
  · exact h0
  · have ha := hasDerivAt_bumpDeriv_mul_desc (j := 1) (k := k) (m := 0) (by norm_num) hu
    have hb := hasDerivAt_bumpDeriv_mul_desc (j := 0) (k := k) (m := 1) (by norm_num) hu
    have h := ha.add hb
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t
      simp only [bumpMomentDeriv]
      simp
    · simp only [bumpMomentDeriv]
      simp
      ring
  · have ha := hasDerivAt_bumpDeriv_mul_desc (j := 2) (k := k) (m := 0) (by norm_num) hu
    have hb := hasDerivAt_bumpDeriv_mul_desc (j := 1) (k := k) (m := 1) (by norm_num) hu
    have hc := hasDerivAt_bumpDeriv_mul_desc (j := 0) (k := k) (m := 2) (by norm_num) hu
    have h := (ha.add (hb.const_mul 2)).add hc
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t
      simp only [bumpMomentDeriv]
      simp
    · simp only [bumpMomentDeriv]
      simp
      ring
  · have ha := hasDerivAt_bumpDeriv_mul_desc (j := 3) (k := k) (m := 0) (by norm_num) hu
    have hb := hasDerivAt_bumpDeriv_mul_desc (j := 2) (k := k) (m := 1) (by norm_num) hu
    have hc := hasDerivAt_bumpDeriv_mul_desc (j := 1) (k := k) (m := 2) (by norm_num) hu
    have hd := hasDerivAt_bumpDeriv_mul_desc (j := 0) (k := k) (m := 3) (by norm_num) hu
    have h := ((ha.add (hb.const_mul 3)).add (hc.const_mul 3)).add hd
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t
      simp only [bumpMomentDeriv]
      simp
    · simp only [bumpMomentDeriv]
      simp
      ring

/-- The fourth-derivative bound for the moment integrand on `[0, 63/64]`. -/
noncomputable def momentBound (k : ℕ) : ℝ :=
  bumpBound 4 + 4 * (bumpBound 3 * (2 * k).descFactorial 1)
    + 6 * (bumpBound 2 * (2 * k).descFactorial 2)
    + 4 * (bumpBound 1 * (2 * k).descFactorial 3)
    + bumpBound 0 * (2 * k).descFactorial 4

/-- The fourth-derivative bound for the moment integrand on `[0, 1/2]`. -/
noncomputable def momentBoundHalf (k : ℕ) : ℝ :=
  bumpBoundHalf 4 + 4 * (bumpBoundHalf 3 * (2 * k).descFactorial 1)
    + 6 * (bumpBoundHalf 2 * (2 * k).descFactorial 2)
    + 4 * (bumpBoundHalf 1 * (2 * k).descFactorial 3)
    + bumpBoundHalf 0 * (2 * k).descFactorial 4

theorem abs_bumpMomentDeriv_four_le {k : ℕ} {u : ℝ} (hu : u ∈ Icc 0 (63 / 64)) :
    |bumpMomentDeriv k 4 u| ≤ momentBound k := by
  have hu0 : (0 : ℝ) ≤ u := hu.1
  have hterm : ∀ (j m : ℕ), j ≤ 4 →
      |bumpDeriv j u * (((2 * k).descFactorial m : ℝ) * u ^ (2 * k - m))|
        ≤ bumpBound j * (2 * k).descFactorial m := by
    intro j m hj
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ)
      ≤ ((2 * k).descFactorial m : ℝ)), abs_of_nonneg (pow_nonneg hu.1 _)]
    have hpow : u ^ (2 * k - m) ≤ 1 :=
      pow_le_one₀ hu.1 (by linarith [hu.2])
    calc |bumpDeriv j u| * (((2 * k).descFactorial m : ℝ) * u ^ (2 * k - m))
        ≤ bumpBound j * (((2 * k).descFactorial m : ℝ) * 1) := by
          refine mul_le_mul (abs_bumpDeriv_le hj hu) ?_ (by positivity)
            (bumpBound_nonneg hj)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = bumpBound j * (2 * k).descFactorial m := by ring
  have htop : |bumpDeriv 4 u * u ^ (2 * k)| ≤ bumpBound 4 := by
    have h := hterm 4 0 (by norm_num)
    simpa using h
  simp only [bumpMomentDeriv, momentBound]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ (hterm 0 4 (by norm_num)))
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add htop ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (hterm 3 1 (by norm_num)) (by norm_num)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      exact mul_le_mul_of_nonneg_left (hterm 2 2 (by norm_num)) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hterm 1 3 (by norm_num)) (by norm_num)

theorem abs_bumpMomentDeriv_four_le_half {k : ℕ} {u : ℝ} (hu : u ∈ Icc 0 (1 / 2)) :
    |bumpMomentDeriv k 4 u| ≤ momentBoundHalf k := by
  have hu0 : (0 : ℝ) ≤ u := hu.1
  have hterm : ∀ (j m : ℕ), j ≤ 4 →
      |bumpDeriv j u * (((2 * k).descFactorial m : ℝ) * u ^ (2 * k - m))|
        ≤ bumpBoundHalf j * (2 * k).descFactorial m := by
    intro j m hj
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ)
      ≤ ((2 * k).descFactorial m : ℝ)), abs_of_nonneg (pow_nonneg hu.1 _)]
    have hpow : u ^ (2 * k - m) ≤ 1 :=
      pow_le_one₀ hu.1 (by linarith [hu.2])
    calc |bumpDeriv j u| * (((2 * k).descFactorial m : ℝ) * u ^ (2 * k - m))
        ≤ bumpBoundHalf j * (((2 * k).descFactorial m : ℝ) * 1) := by
          refine mul_le_mul (abs_bumpDeriv_le_half hj hu) ?_ (by positivity)
            (bumpBoundHalf_nonneg hj)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = bumpBoundHalf j * (2 * k).descFactorial m := by ring
  have htop : |bumpDeriv 4 u * u ^ (2 * k)| ≤ bumpBoundHalf 4 := by
    have h := hterm 4 0 (by norm_num)
    simpa using h
  simp only [bumpMomentDeriv, momentBoundHalf]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ (hterm 0 4 (by norm_num)))
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add htop ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (hterm 3 1 (by norm_num)) (by norm_num)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      exact mul_le_mul_of_nonneg_left (hterm 2 2 (by norm_num)) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hterm 1 3 (by norm_num)) (by norm_num)

end GppBump

#print axioms GppBump.abs_bumpMomentDeriv_four_le
#print axioms GppBump.hasDerivAt_bumpMomentDeriv
