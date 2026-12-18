/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PairingDensityAssembly

/-!
# Far-bump moment cancellation

Two translates of one even bump, placed far out, cancel the two moments
`∫ φ cosh(x/2)` and `∫ φ x sinh(x/2)` of an even test function at a cost that tends to zero
with the distance.  This is the step that removes the two-dimensional moment obstruction from
`density_annihilator_two_moments`.

## Construction

`b = ρ₁` is the even unit bump supported in `(−1, 1)` with `B_c = ∫ b cosh(y/2) ≥ 1`.  Put
`P_Y(x) = b(x − Y) + b(x + Y)`.  Then
`∫ P_Y cosh(x/2) = 2 cosh(Y/2) B_c` and
`∫ P_Y x sinh(x/2) = 2 cosh(Y/2) B_s + 2 Y sinh(Y/2) B_c`.
For `ψ = a P_X + c P_{X+1}` the `2 × 2` moment determinant is
`4 B_c² (X sinh(1/2) + cosh(X/2) sinh((X+1)/2)) > 0`, so any pair of moments is matched by
`(a, c)` of size `O((1 + X) e^{−X/2})`.

## Main results

* `cramer`: the amplitude bound `|a|, |c| ≤ K_b (|mc| + |ms|) (1 + X) / cosh(X/2)`.
* `weak_even_annihilation`: for a measurable weight `D` of polynomial growth with
  `∫ D ‖f̂‖² = 0` for every real test function `f` supported in `[−L/2, L/2]` with
  `f̂(1) = f̂(0) = 0`, for every `L > 0`, one has `∫ D Re φ̂ = 0` for every even real test
  function `φ`.  The two moments `∫ φ cosh(x/2)` and `∫ φ x sinh(x/2)` are cancelled by the far
  bumps `a P_X + c P_{X+1}`, whose pairing is at most `2 (|a| + |c|) ∫ |D| ‖b̂‖`, and this tends
  to zero as `X → ∞`; `density_annihilator_two_moments` handles the remainder.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppPairingDensity GppPairingDensityMoment GppPairingDensityTwo GppPairingDensityGreen
  GppPairingDensityAssembly

namespace GppFarBump

/-- The even unit bump supported in `(−1, 1)`. -/
noncomputable def b : ℝ → ℝ := rho 1 one_pos

theorem b_even (x : ℝ) : b (-x) = b x := by
  unfold b rho
  exact ContDiffBump.normed_neg _ _

theorem b_nonneg (x : ℝ) : 0 ≤ b x := rho_nonneg 1 one_pos x

theorem integral_b : ∫ x : ℝ, b x = 1 := integral_rho 1 one_pos

theorem b_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : b u = 0 := rho_eq_zero 1 one_pos hu

theorem isTestFunction_b : IsTestFunction b := isTestFunction_rho 1 one_pos

theorem integrable_b_mul {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun u => b u * g u) :=
  integrable_cs_mul isTestFunction_b.1.continuous hg isTestFunction_b.2

/-- `B_c = ∫ b cosh(y/2)`. -/
noncomputable def Bc : ℝ := ∫ u : ℝ, b u * Real.cosh (u / 2)

/-- `B_s = ∫ b y sinh(y/2)`. -/
noncomputable def Bs : ℝ := ∫ u : ℝ, b u * (u * Real.sinh (u / 2))

theorem Bc_ge_one : 1 ≤ Bc := by
  have h1 : Integrable (fun u => b u * Real.cosh (u / 2)) :=
    integrable_b_mul (by fun_prop)
  have h2 : Integrable b := isTestFunction_b.1.continuous.integrable_of_hasCompactSupport
    isTestFunction_b.2
  calc (1 : ℝ) = ∫ u, b u := integral_b.symm
    _ ≤ ∫ u, b u * Real.cosh (u / 2) := by
      refine integral_mono h2 h1 fun u => ?_
      have := Real.one_le_cosh (u / 2)
      nlinarith [b_nonneg u]

theorem Bc_pos : 0 < Bc := lt_of_lt_of_le one_pos Bc_ge_one

theorem integral_b_sinh : ∫ u : ℝ, b u * Real.sinh (u / 2) = 0 :=
  integral_even_mul_odd b_even fun x => by simp [neg_div, Real.sinh_neg]

theorem integral_b_ucosh : ∫ u : ℝ, b u * (u * Real.cosh (u / 2)) = 0 :=
  integral_even_mul_odd b_even fun x => by simp [neg_div, Real.cosh_neg]

/-- Shifting the bump: `∫ b(x + y) h(x) = ∫ b(u) h(u − y)`. -/
theorem int_shift (y : ℝ) (h : ℝ → ℝ) :
    ∫ x : ℝ, b (x + y) * h x = ∫ u : ℝ, b u * h (u - y) := by
  have := integral_add_right_eq_self (fun u : ℝ => b u * h (u - y)) y (μ := volume)
  simpa using this

theorem mcShift (y : ℝ) :
    ∫ u : ℝ, b u * Real.cosh ((u + y) / 2) = Real.cosh (y / 2) * Bc := by
  have e : ∀ u : ℝ, b u * Real.cosh ((u + y) / 2) =
      Real.cosh (y / 2) * (b u * Real.cosh (u / 2)) + Real.sinh (y / 2) * (b u * Real.sinh (u / 2)) := by
    intro u
    rw [show (u + y) / 2 = u / 2 + y / 2 by ring, Real.cosh_add]
    ring
  simp_rw [e]
  rw [integral_add ((integrable_b_mul (by fun_prop)).const_mul _)
    ((integrable_b_mul (by fun_prop)).const_mul _), integral_const_mul, integral_const_mul,
    integral_b_sinh]
  simp [Bc]

theorem int_comb2 {f1 f2 : ℝ → ℝ} (h1 : Integrable f1) (h2 : Integrable f2) (c1 c2 : ℝ) :
    ∫ u : ℝ, (c1 * f1 u + c2 * f2 u) = c1 * (∫ u, f1 u) + c2 * (∫ u, f2 u) := by
  rw [integral_add (h1.const_mul c1) (h2.const_mul c2), integral_const_mul, integral_const_mul]

theorem int_comb4 {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Integrable f1) (h2 : Integrable f2)
    (h3 : Integrable f3) (h4 : Integrable f4) (c1 c2 c3 c4 : ℝ) :
    ∫ u : ℝ, (c1 * f1 u + c2 * f2 u + c3 * f3 u + c4 * f4 u) =
      c1 * (∫ u, f1 u) + c2 * (∫ u, f2 u) + c3 * (∫ u, f3 u) + c4 * (∫ u, f4 u) := by
  have a : Integrable (fun u => c1 * f1 u + c2 * f2 u) :=
    (h1.const_mul c1).add (h2.const_mul c2)
  have a' : Integrable (fun u => c1 * f1 u + c2 * f2 u + c3 * f3 u) :=
    a.add (h3.const_mul c3)
  rw [integral_add a' (h4.const_mul c4), integral_add a (h3.const_mul c3),
    integral_add (h1.const_mul c1) (h2.const_mul c2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

theorem msShift (y : ℝ) :
    ∫ u : ℝ, b u * ((u + y) * Real.sinh ((u + y) / 2)) =
      Real.cosh (y / 2) * Bs + y * Real.sinh (y / 2) * Bc := by
  have e : ∀ u : ℝ, b u * ((u + y) * Real.sinh ((u + y) / 2)) =
      Real.cosh (y / 2) * (b u * (u * Real.sinh (u / 2))) +
      Real.sinh (y / 2) * (b u * (u * Real.cosh (u / 2))) +
      (y * Real.cosh (y / 2)) * (b u * Real.sinh (u / 2)) +
      (y * Real.sinh (y / 2)) * (b u * Real.cosh (u / 2)) := by
    intro u
    rw [show (u + y) / 2 = u / 2 + y / 2 by ring, Real.sinh_add]
    ring
  simp_rw [e]
  rw [int_comb4 (integrable_b_mul (by fun_prop)) (integrable_b_mul (by fun_prop))
    (integrable_b_mul (by fun_prop)) (integrable_b_mul (by fun_prop)),
    integral_b_ucosh, integral_b_sinh]
  simp only [Bs, Bc]
  ring

theorem isTestFunction_shift (z : ℝ) : IsTestFunction (fun x => b (x + z)) :=
  ⟨isTestFunction_b.1.comp (contDiff_id.add contDiff_const),
    isTestFunction_b.2.comp_homeomorph (Homeomorph.addRight z)⟩

/-- The symmetric pair of translates. -/
noncomputable def P (Y : ℝ) (x : ℝ) : ℝ := b (x + -Y) + b (x + Y)

theorem P_even (Y x : ℝ) : P Y (-x) = P Y x := by
  unfold P
  have h1 : b (-x + -Y) = b (x + Y) := by rw [← b_even]; congr 1; ring
  have h2 : b (-x + Y) = b (x + -Y) := by rw [← b_even]; congr 1; ring
  rw [h1, h2]; ring

theorem isTestFunction_P (Y : ℝ) : IsTestFunction (P Y) :=
  isTestFunction_add (isTestFunction_shift (-Y)) (isTestFunction_shift Y)

theorem P_eq_zero {Y x : ℝ} (hx : |Y| + 1 ≤ |x|) : P Y x = 0 := by
  unfold P
  have h1 : 1 ≤ |x + -Y| := by
    have := abs_sub_abs_le_abs_sub x Y
    rw [← sub_eq_add_neg]; linarith
  have h2 : 1 ≤ |x + Y| := by
    have := abs_sub_abs_le_abs_sub x (-Y)
    rw [abs_neg, sub_neg_eq_add] at this; linarith
  rw [b_eq_zero h1, b_eq_zero h2]; simp

theorem integrable_shift_mul (z : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => b (x + z) * g x) :=
  integrable_cs_mul (isTestFunction_shift z).1.continuous hg (isTestFunction_shift z).2

theorem shift_c (y : ℝ) :
    ∫ x : ℝ, b (x + y) * Real.cosh (x / 2) = Real.cosh (y / 2) * Bc := by
  rw [int_shift y (fun x => Real.cosh (x / 2))]
  have := mcShift (-y)
  simp only [← sub_eq_add_neg, neg_div, Real.cosh_neg] at this
  exact this

theorem shift_s (y : ℝ) :
    ∫ x : ℝ, b (x + y) * (x * Real.sinh (x / 2)) =
      Real.cosh (y / 2) * Bs + y * Real.sinh (y / 2) * Bc := by
  rw [int_shift y (fun x => x * Real.sinh (x / 2))]
  have := msShift (-y)
  simp only [← sub_eq_add_neg, neg_div, Real.cosh_neg, Real.sinh_neg] at this
  rw [this]; ring

theorem moment_c (Y : ℝ) :
    ∫ x : ℝ, P Y x * Real.cosh (x / 2) = 2 * Real.cosh (Y / 2) * Bc := by
  simp only [P, add_mul]
  rw [integral_add (integrable_shift_mul _ (by fun_prop)) (integrable_shift_mul _ (by fun_prop)),
    shift_c, shift_c]
  simp only [neg_div, Real.cosh_neg]
  ring

theorem moment_s (Y : ℝ) :
    ∫ x : ℝ, P Y x * (x * Real.sinh (x / 2)) =
      2 * Real.cosh (Y / 2) * Bs + 2 * Y * Real.sinh (Y / 2) * Bc := by
  simp only [P, add_mul]
  rw [integral_add (integrable_shift_mul _ (by fun_prop)) (integrable_shift_mul _ (by fun_prop)),
    shift_s, shift_s]
  simp only [neg_div, Real.cosh_neg, Real.sinh_neg]
  ring

/-! ### The `2 × 2` moment system -/

/-- The `cosh` moment of `P_Y`. -/
noncomputable def M1 (Y : ℝ) : ℝ := 2 * Real.cosh (Y / 2) * Bc

/-- The `x sinh` moment of `P_Y`. -/
noncomputable def M2 (Y : ℝ) : ℝ := 2 * Real.cosh (Y / 2) * Bs + 2 * Y * Real.sinh (Y / 2) * Bc

theorem moment_c' (Y : ℝ) : ∫ x : ℝ, P Y x * Real.cosh (x / 2) = M1 Y := moment_c Y

theorem moment_s' (Y : ℝ) : ∫ x : ℝ, P Y x * (x * Real.sinh (x / 2)) = M2 Y := by
  rw [moment_s]; unfold M2; ring

theorem sinh_diff (X : ℝ) :
    Real.cosh (X / 2) * Real.sinh ((X + 1) / 2) - Real.cosh ((X + 1) / 2) * Real.sinh (X / 2) =
      Real.sinh (1 / 2) := by
  have h := Real.sinh_sub ((X + 1) / 2) (X / 2)
  rw [show (X + 1) / 2 - X / 2 = 1 / 2 by ring] at h
  linarith

/-- The determinant of the moment matrix of `(P_X, P_{X+1})`. -/
theorem det_eq (X : ℝ) :
    M1 X * M2 (X + 1) - M1 (X + 1) * M2 X =
      4 * Bc ^ 2 * (X * Real.sinh (1 / 2) + Real.cosh (X / 2) * Real.sinh ((X + 1) / 2)) := by
  have h := sinh_diff X
  unfold M1 M2
  linear_combination (4 * Bc ^ 2 * X) * h

theorem sinh_half_pos : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)

/-- `cosh(1/2) / sinh(1/2)`, the bound on `coth` away from the origin. -/
noncomputable def K0 : ℝ := Real.cosh (1 / 2) / Real.sinh (1 / 2)

/-- The constant of the amplitude bound. -/
noncomputable def Kb : ℝ := K0 * ((|Bs| + 2 * Bc) / (2 * Bc ^ 2))

theorem cosh_le_K0_sinh {X : ℝ} (hX : 0 ≤ X) :
    Real.cosh ((X + 1) / 2) ≤ K0 * Real.sinh ((X + 1) / 2) := by
  have h := Real.sinh_sub ((X + 1) / 2) (1 / 2)
  rw [show (X + 1) / 2 - 1 / 2 = X / 2 by ring] at h
  have h0 : 0 ≤ Real.sinh (X / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  unfold K0
  rw [div_mul_eq_mul_div, le_div_iff₀ sinh_half_pos]
  nlinarith

/-- **Amplitude bound.** The two moments `(mc, ms)` are matched by `a P_X + c P_{X+1}` with
`|a|, |c| ≤ K_b (|mc| + |ms|) (1 + X) / cosh(X/2)`. -/
theorem cramer (mc ms X : ℝ) (hX : 0 ≤ X) :
    ∃ a c : ℝ, a * M1 X + c * M1 (X + 1) = mc ∧ a * M2 X + c * M2 (X + 1) = ms ∧
      |a| ≤ Kb * (|mc| + |ms|) * ((1 + X) / Real.cosh (X / 2)) ∧
      |c| ≤ Kb * (|mc| + |ms|) * ((1 + X) / Real.cosh (X / 2)) := by
  have hBc := Bc_ge_one
  have hBc0 : 0 < Bc := Bc_pos
  set C1 := Real.cosh (X / 2) with hC1
  set C2 := Real.cosh ((X + 1) / 2) with hC2
  set S2 := Real.sinh ((X + 1) / 2) with hS2
  set s1 := Real.sinh (X / 2) with hs1
  have hC1ge : 1 ≤ C1 := Real.one_le_cosh _
  have hC1pos : 0 < C1 := by linarith
  have hC12 : C1 ≤ C2 := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
  have hC2ge : 1 ≤ C2 := Real.one_le_cosh _
  have hS2ge : Real.sinh (1 / 2) ≤ S2 := Real.sinh_le_sinh.mpr (by linarith)
  have hS2pos : 0 < S2 := lt_of_lt_of_le sinh_half_pos hS2ge
  have hS2C2 : S2 ≤ C2 := (Real.sinh_lt_cosh _).le
  have hs1nn : 0 ≤ s1 := Real.sinh_nonneg_iff.mpr (by positivity)
  have hs1C1 : s1 ≤ C1 := (Real.sinh_lt_cosh _).le
  have hK : C2 ≤ K0 * S2 := cosh_le_K0_sinh hX
  have hK0pos : 0 < K0 := div_pos (Real.cosh_pos _) sinh_half_pos
  set Δ := M1 X * M2 (X + 1) - M1 (X + 1) * M2 X with hΔ
  have hΔeq : Δ = 4 * Bc ^ 2 * (X * Real.sinh (1 / 2) + C1 * S2) := det_eq X
  have hΔlow : 4 * Bc ^ 2 * (C1 * S2) ≤ Δ := by
    rw [hΔeq]
    have : 0 ≤ X * Real.sinh (1 / 2) := mul_nonneg hX sinh_half_pos.le
    nlinarith [sq_nonneg Bc]
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlow
  set W := |mc| + |ms| with hW
  have hW0 : 0 ≤ W := by positivity
  set H := |Bs| + (X + 2) * Bc with hH
  have hBs0 : 0 ≤ |Bs| := abs_nonneg _
  have hHBc : Bc ≤ H := by nlinarith
  have hH0 : 0 ≤ H := by linarith
  have hC20 : 0 ≤ C2 := by linarith
  have hM1X : |M1 X| ≤ 2 * C2 * H := by
    unfold M1
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul hC12 hHBc hBc0.le hC20
    linarith
  have hM1X1 : |M1 (X + 1)| ≤ 2 * C2 * H := by
    unfold M1
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hHBc hC20
    show 2 * C2 * Bc ≤ 2 * C2 * H
    linarith
  have hM2X : |M2 X| ≤ 2 * C2 * H := by
    unfold M2
    have p1 : C1 * |Bs| ≤ C2 * |Bs| := mul_le_mul_of_nonneg_right hC12 hBs0
    have p2 : s1 * (X * Bc) ≤ C2 * (X * Bc) :=
      mul_le_mul_of_nonneg_right (hs1C1.trans hC12) (by positivity)
    have p3 : C1 * Bs ≤ C1 * |Bs| := mul_le_mul_of_nonneg_left (le_abs_self _) hC1pos.le
    have p3' : -(C1 * |Bs|) ≤ C1 * Bs := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le Bs) hC1pos.le
      linarith
    have p4 : 0 ≤ C2 * Bc := by positivity
    have p5 : 0 ≤ s1 * (X * Bc) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hM2X1 : |M2 (X + 1)| ≤ 2 * C2 * H := by
    unfold M2
    have p1 : S2 * ((X + 1) * Bc) ≤ C2 * ((X + 1) * Bc) :=
      mul_le_mul_of_nonneg_right hS2C2 (by positivity)
    have p3 : C2 * Bs ≤ C2 * |Bs| := mul_le_mul_of_nonneg_left (le_abs_self _) hC20
    have p3' : -(C2 * |Bs|) ≤ C2 * Bs := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le Bs) hC20
      linarith
    have p4 : 0 ≤ C2 * Bc := by positivity
    have p5 : 0 ≤ S2 * ((X + 1) * Bc) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have num_bound1 : |mc * M2 (X + 1) - ms * M1 (X + 1)| ≤ W * (2 * C2 * H) := by
    calc |mc * M2 (X + 1) - ms * M1 (X + 1)| ≤ |mc * M2 (X + 1)| + |ms * M1 (X + 1)| := abs_sub _ _
      _ = |mc| * |M2 (X + 1)| + |ms| * |M1 (X + 1)| := by rw [abs_mul, abs_mul]
      _ ≤ |mc| * (2 * C2 * H) + |ms| * (2 * C2 * H) := by
          gcongr
      _ = W * (2 * C2 * H) := by rw [hW]; ring
  have num_bound2 : |ms * M1 X - mc * M2 X| ≤ W * (2 * C2 * H) := by
    calc |ms * M1 X - mc * M2 X| ≤ |ms * M1 X| + |mc * M2 X| := abs_sub _ _
      _ = |ms| * |M1 X| + |mc| * |M2 X| := by rw [abs_mul, abs_mul]
      _ ≤ |ms| * (2 * C2 * H) + |mc| * (2 * C2 * H) := by
          gcongr
      _ = W * (2 * C2 * H) := by rw [hW]; ring
  have key : ∀ N : ℝ, |N| ≤ W * (2 * C2 * H) →
      |N / Δ| ≤ Kb * (|mc| + |ms|) * ((1 + X) / C1) := by
    intro N hN
    rw [abs_div, abs_of_pos hΔpos, div_le_iff₀ hΔpos]
    have hKb0 : 0 ≤ Kb := by
      unfold Kb
      positivity
    have e1 : Kb * (|mc| + |ms|) * ((1 + X) / C1) * (4 * Bc ^ 2 * (C1 * S2)) ≤
        Kb * (|mc| + |ms|) * ((1 + X) / C1) * Δ :=
      mul_le_mul_of_nonneg_left hΔlow (by positivity)
    have e2 : Kb * (|mc| + |ms|) * ((1 + X) / C1) * (4 * Bc ^ 2 * (C1 * S2)) =
        2 * K0 * S2 * (|Bs| + 2 * Bc) * (1 + X) * W := by
      unfold Kb
      rw [← hW]
      field_simp
      ring
    have hHle : H ≤ (|Bs| + 2 * Bc) * (1 + X) := by
      have := mul_nonneg hBs0 hX
      rw [hH]; nlinarith
    have e3 : C2 * H ≤ (K0 * S2) * ((|Bs| + 2 * Bc) * (1 + X)) :=
      mul_le_mul hK hHle hH0 (by positivity)
    have e4 : W * (2 * C2 * H) ≤ 2 * K0 * S2 * (|Bs| + 2 * Bc) * (1 + X) * W := by
      have := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 2 * W)
      linarith
    linarith
  refine ⟨(mc * M2 (X + 1) - ms * M1 (X + 1)) / Δ, (ms * M1 X - mc * M2 X) / Δ, ?_, ?_, ?_, ?_⟩
  · field_simp
    rw [hΔ]; ring
  · field_simp
    rw [hΔ]; ring
  · exact key _ num_bound1
  · exact key _ num_bound2

/-! ### The transform of the correction -/

theorem hline_shift (z t : ℝ) :
    hline (fun x => b (x + z)) t = Complex.exp (Complex.I * ((t * (-z) : ℝ) : ℂ)) * hline b t := by
  have := hline_translate b (-z) t
  simpa [sub_neg_eq_add] using this

theorem norm_hline_P_le (Y t : ℝ) : ‖hline (P Y) t‖ ≤ 2 * ‖hline b t‖ := by
  have e : hline (P Y) t = hline (fun x => b (x + -Y)) t + hline (fun x => b (x + Y)) t :=
    hline_add (isTestFunction_shift (-Y)) (isTestFunction_shift Y) t
  rw [e, hline_shift, hline_shift]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]
  linarith

/-- The two-translate correction `a P_X + c P_{X+1}`. -/
noncomputable def psi (a c X : ℝ) : ℝ → ℝ := (fun u => a * P X u) + (fun u => c * P (X + 1) u)

theorem isTestFunction_psi (a c X : ℝ) : IsTestFunction (psi a c X) :=
  isTestFunction_add (isTestFunction_const_mul a (isTestFunction_P X))
    (isTestFunction_const_mul c (isTestFunction_P (X + 1)))

theorem psi_apply (a c X x : ℝ) : psi a c X x = a * P X x + c * P (X + 1) x := rfl

theorem psi_even (a c X x : ℝ) : psi a c X (-x) = psi a c X x := by
  simp only [psi_apply, P_even]

theorem norm_hline_psi_le (a c X t : ℝ) :
    ‖hline (psi a c X) t‖ ≤ (2 * (|a| + |c|)) * ‖hline b t‖ := by
  unfold psi
  rw [hline_add (isTestFunction_const_mul a (isTestFunction_P X))
    (isTestFunction_const_mul c (isTestFunction_P (X + 1))), hline_const_mul, hline_const_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := norm_hline_P_le X t
  have h2 := norm_hline_P_le (X + 1) t
  have : |a| * ‖hline (P X) t‖ ≤ |a| * (2 * ‖hline b t‖) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have : |c| * ‖hline (P (X + 1)) t‖ ≤ |c| * (2 * ‖hline b t‖) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  nlinarith

theorem integral_psi_c (a c X : ℝ) :
    ∫ x : ℝ, psi a c X x * Real.cosh (x / 2) = a * M1 X + c * M1 (X + 1) := by
  have e : ∀ x : ℝ, psi a c X x * Real.cosh (x / 2) =
      a * (P X x * Real.cosh (x / 2)) + c * (P (X + 1) x * Real.cosh (x / 2)) := by
    intro x; rw [psi_apply]; ring
  simp_rw [e]
  rw [int_comb2 (integrable_cs_mul (isTestFunction_P X).1.continuous (by fun_prop)
      (isTestFunction_P X).2)
    (integrable_cs_mul (isTestFunction_P (X + 1)).1.continuous (by fun_prop)
      (isTestFunction_P (X + 1)).2), moment_c', moment_c']

theorem integral_psi_s (a c X : ℝ) :
    ∫ x : ℝ, psi a c X x * (x * Real.sinh (x / 2)) = a * M2 X + c * M2 (X + 1) := by
  have e : ∀ x : ℝ, psi a c X x * (x * Real.sinh (x / 2)) =
      a * (P X x * (x * Real.sinh (x / 2))) + c * (P (X + 1) x * (x * Real.sinh (x / 2))) := by
    intro x; rw [psi_apply]; ring
  simp_rw [e]
  rw [int_comb2 (integrable_cs_mul (isTestFunction_P X).1.continuous (by fun_prop)
      (isTestFunction_P X).2)
    (integrable_cs_mul (isTestFunction_P (X + 1)).1.continuous (by fun_prop)
      (isTestFunction_P (X + 1)).2), moment_s', moment_s']

/-! ### Polynomially weighted integrability -/

theorem integrable_abs_mul_hline {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {f : ℝ → ℝ}
    (hf : IsTestFunction f) : Integrable (fun t : ℝ => |D t| * ‖hline f t‖) := by
  obtain ⟨C, N, hC⟩ := hb
  have hdom : Integrable (fun t : ℝ => C * (|t| ^ 0 * ‖hline f t‖ + |t| ^ N * ‖hline f t‖)) :=
    ((integrable_pow_mul_hline hf 0).add (integrable_pow_mul_hline hf N)).const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((continuous_abs.measurable.comp hD).aestronglyMeasurable).mul (hline_continuous hf).norm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
    have := mul_le_mul_of_nonneg_right (hC t) (norm_nonneg (hline f t))
    simp only [pow_zero, one_mul]
    nlinarith

theorem integrable_D_re {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {f : ℝ → ℝ}
    (hf : IsTestFunction f) : Integrable (fun t : ℝ => D t * (hline f t).re) := by
  refine (integrable_abs_mul_hline hD hb hf).mono' ?_ ?_
  · exact hD.aestronglyMeasurable.mul
      (Complex.continuous_re.comp (hline_continuous hf)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

/-- `(1 + X) / cosh(X/2) → 0`. -/
theorem tendsto_ratio : Tendsto (fun X : ℝ => (1 + X) / Real.cosh (X / 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun X : ℝ => X / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
  have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h4 : Tendsto (fun X : ℝ => 4 * ((X / 2) * Real.exp (-(X / 2))) + 2 * Real.exp (-(X / 2)))
      atTop (nhds 0) := by
    simpa using (h2.const_mul 4).add (h3.const_mul 2)
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun X hX => ?_)
    ((eventually_ge_atTop 0).mono fun X hX => ?_) h4
  · have := Real.cosh_pos (X / 2)
    positivity
  · have hc : 0 < Real.cosh (X / 2) := Real.cosh_pos _
    rw [div_le_iff₀ hc]
    have h5 : Real.exp (-(X / 2)) * Real.cosh (X / 2) ≥ 1 / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
      have := Real.exp_pos (X / 2)
      have e : (Real.exp (X / 2))⁻¹ * ((Real.exp (X / 2) + (Real.exp (X / 2))⁻¹) / 2) =
          1 / 2 + ((Real.exp (X / 2))⁻¹) ^ 2 / 2 := by
        field_simp
      rw [e]
      nlinarith [sq_nonneg ((Real.exp (X / 2))⁻¹)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * (1 + X))
    nlinarith

/-! ### The weak-form annihilation theorem -/

/-- The residual `φ − a P_X − c P_{X+1}`. -/
noncomputable def phiRes (φ : ℝ → ℝ) (a c X : ℝ) : ℝ → ℝ :=
  φ + fun x => (-1 : ℝ) * psi a c X x

theorem phiRes_apply (φ : ℝ → ℝ) (a c X x : ℝ) : phiRes φ a c X x = φ x - psi a c X x := by
  simp [phiRes, sub_eq_add_neg]

theorem isTestFunction_phiRes {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (a c X : ℝ) :
    IsTestFunction (phiRes φ a c X) :=
  isTestFunction_add hφ (isTestFunction_const_mul (-1) (isTestFunction_psi a c X))

theorem hline_phiRes {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (a c X t : ℝ) :
    hline (phiRes φ a c X) t = hline φ t - hline (psi a c X) t := by
  unfold phiRes
  rw [hline_add hφ (isTestFunction_const_mul (-1) (isTestFunction_psi a c X)), hline_const_mul]
  push_cast
  ring

/-- **Support bound.** A real test function vanishes outside some `[−R, R]`; this is the `L₀`
fixed before the far bumps are placed at distance `X ≥ L₀`. -/
theorem exists_support_bound {φ : ℝ → ℝ} (hφ : IsTestFunction φ) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → φ x = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hφ.2.isCompact.isBounded
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  have := hR x (subset_tsupport _ hne)
  rw [Real.norm_eq_abs] at this
  linarith

/-- **Weak-form annihilation (corrected (7)).**  Let `D` be a measurable weight of polynomial
growth with `∫ D ‖f̂‖² = 0` for every real test function `f` supported in `[−L/2, L/2]` with
`f̂(1) = f̂(0) = 0`, for every `L > 0`.  Then `∫ D Re φ̂ = 0` for every even real test function
`φ`. -/
theorem weak_even_annihilation {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D)
    (H : ∀ L : ℝ, 0 < L → ∀ f : ℝ → ℝ, IsTestFunction f →
      (∀ y : ℝ, L / 2 < |y| → f y = 0) → spectralTransform f 1 = 0 → spectralTransform f 0 = 0 →
        ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (hφe : ∀ x, φ (-x) = φ x) :
    ∫ t : ℝ, D t * (hline φ t).re = 0 := by
  obtain ⟨R, hR⟩ := exists_support_bound hφ
  set mc := ∫ x : ℝ, φ x * Real.cosh (x / 2) with hmc
  set ms := ∫ x : ℝ, φ x * (x * Real.sinh (x / 2)) with hms
  set I0 := ∫ t : ℝ, D t * (hline φ t).re with hI0
  set Cb := ∫ t : ℝ, |D t| * ‖hline b t‖ with hCb
  have hCb0 : 0 ≤ Cb := integral_nonneg fun t => by positivity
  have hbib := integrable_abs_mul_hline hD hb isTestFunction_b
  have claim : ∀ X : ℝ, max R 0 ≤ X →
      |I0| ≤ (4 * Kb * (|mc| + |ms|) * Cb) * ((1 + X) / Real.cosh (X / 2)) := by
    intro X hX
    have hX0 : 0 ≤ X := le_trans (le_max_right _ _) hX
    have hRX : R ≤ X := le_trans (le_max_left _ _) hX
    obtain ⟨a, c, h1, h2, ha, hc⟩ := cramer mc ms X hX0
    have hψ := isTestFunction_psi a c X
    have hφ' := isTestFunction_phiRes hφ a c X
    have hev : ∀ x, phiRes φ a c X (-x) = phiRes φ a c X x := by
      intro x; rw [phiRes_apply, phiRes_apply, hφe, psi_even]
    have hsupp : ∀ x : ℝ, X + 2 < |x| → phiRes φ a c X x = 0 := by
      intro x hx
      rw [phiRes_apply, psi_apply, hR x (by linarith), P_eq_zero (Y := X) (by
        rw [abs_of_nonneg hX0]; linarith), P_eq_zero (Y := X + 1) (by
        rw [abs_of_nonneg (by linarith)]; linarith)]
      ring
    have hcos : Continuous fun x : ℝ => Real.cosh (x / 2) := by fun_prop
    have hxs : Continuous fun x : ℝ => x * Real.sinh (x / 2) := by fun_prop
    have m1 : ∫ x : ℝ, phiRes φ a c X x * Real.cosh (x / 2) = 0 := by
      simp_rw [phiRes_apply, sub_mul]
      rw [integral_sub (integrable_cs_mul hφ.1.continuous hcos hφ.2)
        (integrable_cs_mul hψ.1.continuous hcos hψ.2), integral_psi_c, h1]
      simp [hmc]
    have m2 : ∫ x : ℝ, phiRes φ a c X x * (x * Real.sinh (x / 2)) = 0 := by
      simp_rw [phiRes_apply, sub_mul]
      rw [integral_sub (integrable_cs_mul hφ.1.continuous hxs hφ.2)
        (integrable_cs_mul hψ.1.continuous hxs hψ.2), integral_psi_s, h2]
      simp [hms]
    have hann := density_annihilator_two_moments hD hb (L := X + 3) (L'' := X + 2)
      (by linarith) (by linarith) (H (X + 3) (by linarith)) hφ' hev hsupp m1 m2
    have hsplit : I0 = ∫ t : ℝ, D t * (hline (psi a c X) t).re := by
      have e : ∀ t : ℝ, D t * (hline (phiRes φ a c X) t).re =
          D t * (hline φ t).re - D t * (hline (psi a c X) t).re := by
        intro t; rw [hline_phiRes hφ]; simp only [Complex.sub_re]; ring
      simp_rw [e] at hann
      rw [integral_sub (integrable_D_re hD hb hφ) (integrable_D_re hD hb hψ)] at hann
      linarith
    have hψb : |∫ t : ℝ, D t * (hline (psi a c X) t).re| ≤ 2 * (|a| + |c|) * Cb := by
      have hint : Integrable (fun t : ℝ => 2 * (|a| + |c|) * (|D t| * ‖hline b t‖)) :=
        hbib.const_mul _
      have := norm_integral_le_of_norm_le hint (f := fun t : ℝ => D t * (hline (psi a c X) t).re)
        (Filter.Eventually.of_forall fun t => ?_)
      · rw [Real.norm_eq_abs, integral_const_mul] at this
        exact this
      · rw [Real.norm_eq_abs, abs_mul]
        have h3 := mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (norm_hline_psi_le a c X t)) (abs_nonneg (D t))
        calc |D t| * |(hline (psi a c X) t).re| ≤ |D t| * (2 * (|a| + |c|) * ‖hline b t‖) := h3
          _ = 2 * (|a| + |c|) * (|D t| * ‖hline b t‖) := by ring
    rw [hsplit]
    refine hψb.trans ?_
    have : |a| + |c| ≤ 2 * (Kb * (|mc| + |ms|) * ((1 + X) / Real.cosh (X / 2))) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hCb0]
  have hT := (tendsto_ratio.const_mul (4 * Kb * (|mc| + |ms|) * Cb))
  have : |I0| ≤ 0 := by
    refine ge_of_tendsto (by simpa using hT) ?_
    exact (eventually_ge_atTop (max R 0)).mono claim
  exact abs_nonpos_iff.mp this

end GppFarBump

#print axioms GppFarBump.cramer
#print axioms GppFarBump.weak_even_annihilation
