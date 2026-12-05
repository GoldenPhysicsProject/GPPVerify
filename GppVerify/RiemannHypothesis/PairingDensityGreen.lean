/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ExplicitFormulaE1Strip

/-!
# Density with both moments killed, part B: inverting `(∂² − ¼)²` on the window

Write `L f = f'' − f/4`. This module proves two statements about real test functions `φ`
(smooth, compactly supported) vanishing outside `[−A, A]`.

* `exists_antiderivative2`: if `∫ φ e^{y/2} = 0` and `∫ φ e^{−y/2} = 0`, there is a test function
  `χ` vanishing outside `[−A, A]` with `L χ = φ`.
* `exists_antiderivative4`: if moreover `∫ φ y e^{y/2} = 0` and `∫ φ y e^{−y/2} = 0`, there is a test
  function `ψ` vanishing outside `[−A, A]` with `L (L ψ) = φ`, that is `(∂² − ¼)² ψ = φ`.

## Proof

The Green's function of `∂² − ¼` is `2 sinh(s/2)`, and
`χ(x) = ∫_{−A−1}^{x} 2 sinh((x − y)/2) φ(y) dy = e^{x/2} I₋(x) − e^{−x/2} I₊(x)` with
`I_±(x) = ∫_{−A−1}^{x} φ(y) e^{±y/2} dy`. Both `I_±` are primitives of smooth functions, hence
smooth; `χ' = ½ (e^{x/2} I₋ + e^{−x/2} I₊)` (the two `φ` terms cancel) and `χ'' = χ/4 + φ`.
`χ = 0` below `−A` because `φ = 0` there, and `χ = 0` above `A` because `I_±(x)` is the full moment
`∫ φ e^{±y/2}`, which vanishes.

For the fourth-order statement apply this twice. Integration by parts (`moment_transfer`) turns the
moments of `χ = L⁻¹ φ` into moments of `φ` against `x e^{±x/2}`, because
`L (x e^{x/2}) = e^{x/2}` and `L (x e^{−x/2}) = −e^{−x/2}`: so `∫ χ e^{y/2} = ∫ φ y e^{y/2}` and
`∫ χ e^{−y/2} = −∫ φ y e^{−y/2}`, which vanish by hypothesis, and the second application gives `ψ`.
-/

open MeasureTheory Set Filter Topology intervalIntegral GppMeyerSpectralWeil GppExplicitFormulaE1
open scoped ContDiff

namespace GppPairingDensityGreen

/-- `L f = f'' − f/4`, so that `(t² + ¼)` is its symbol on the critical line. -/
noncomputable def L (f : ℝ → ℝ) : ℝ → ℝ := fun x => deriv (deriv f) x - f x / 4

/-! ### Primitives of smooth functions are smooth -/

theorem contDiff_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ y in a..x, g y) := by
  rw [contDiff_infty_iff_deriv]
  have hd : ∀ x, HasDerivAt (fun x => ∫ y in a..x, g y) (g x) x := fun x =>
    (hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have : deriv (fun x => ∫ y in a..x, g y) = g := funext fun x => (hd x).deriv
  rw [this]; exact hg

/-! ### The Green's function of `∂² − ¼` -/

/-- `I₊(x) = ∫_{−A−1}^{x} φ e^{y/2}`. -/
noncomputable def Ip (φ : ℝ → ℝ) (A x : ℝ) : ℝ := ∫ y in (-A - 1)..x, φ y * Real.exp (y / 2)

/-- `I₋(x) = ∫_{−A−1}^{x} φ e^{−y/2}`. -/
noncomputable def Im (φ : ℝ → ℝ) (A x : ℝ) : ℝ := ∫ y in (-A - 1)..x, φ y * Real.exp (-(y / 2))

/-- `χ(x) = e^{x/2} I₋(x) − e^{−x/2} I₊(x)`. -/
noncomputable def green (φ : ℝ → ℝ) (A : ℝ) : ℝ → ℝ := fun x =>
  Real.exp (x / 2) * Im φ A x - Real.exp (-(x / 2)) * Ip φ A x

theorem contDiff_exp_half : ContDiff ℝ ∞ fun x : ℝ => Real.exp (x / 2) := by fun_prop
theorem contDiff_exp_neg_half : ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(x / 2)) := by fun_prop

theorem contDiff_Ip {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (A : ℝ) : ContDiff ℝ ∞ (Ip φ A) :=
  contDiff_primitive (hφ.mul contDiff_exp_half) _

theorem contDiff_Im {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (A : ℝ) : ContDiff ℝ ∞ (Im φ A) :=
  contDiff_primitive (hφ.mul contDiff_exp_neg_half) _

theorem contDiff_green {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (A : ℝ) : ContDiff ℝ ∞ (green φ A) :=
  (contDiff_exp_half.mul (contDiff_Im hφ A)).sub (contDiff_exp_neg_half.mul (contDiff_Ip hφ A))

theorem hasDerivAt_Ip {φ : ℝ → ℝ} (hφ : Continuous φ) (A x : ℝ) :
    HasDerivAt (Ip φ A) (φ x * Real.exp (x / 2)) x :=
  ((hφ.mul (by fun_prop : Continuous fun y : ℝ => Real.exp (y / 2))).integral_hasStrictDerivAt _ x).hasDerivAt

theorem hasDerivAt_Im {φ : ℝ → ℝ} (hφ : Continuous φ) (A x : ℝ) :
    HasDerivAt (Im φ A) (φ x * Real.exp (-(x / 2))) x :=
  ((hφ.mul (by fun_prop : Continuous fun y : ℝ => Real.exp (-(y / 2)))).integral_hasStrictDerivAt _ x).hasDerivAt

theorem hasDerivAt_exp_half (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
  have := ((hasDerivAt_id x).div_const 2).exp
  simpa using this

theorem hasDerivAt_exp_neg_half (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x / 2))) (Real.exp (-(x / 2)) * (-(1 / 2))) x := by
  have := ((hasDerivAt_id x).div_const 2).neg.exp
  simpa using this

/-- First derivative of `green`: `χ' = ½ (e^{x/2} I₋ + e^{−x/2} I₊)`. -/
noncomputable def green1 (φ : ℝ → ℝ) (A : ℝ) : ℝ → ℝ := fun x =>
  (1 / 2) * (Real.exp (x / 2) * Im φ A x + Real.exp (-(x / 2)) * Ip φ A x)

theorem hasDerivAt_green {φ : ℝ → ℝ} (hφ : Continuous φ) (A x : ℝ) :
    HasDerivAt (green φ A) (green1 φ A x) x := by
  have h := ((hasDerivAt_exp_half x).mul (hasDerivAt_Im hφ A x)).sub
    ((hasDerivAt_exp_neg_half x).mul (hasDerivAt_Ip hφ A x))
  refine h.congr_deriv ?_
  unfold green1
  ring

theorem hasDerivAt_green1 {φ : ℝ → ℝ} (hφ : Continuous φ) (A x : ℝ) :
    HasDerivAt (green1 φ A) (green φ A x / 4 + φ x) x := by
  have h := (((hasDerivAt_exp_half x).mul (hasDerivAt_Im hφ A x)).add
    ((hasDerivAt_exp_neg_half x).mul (hasDerivAt_Ip hφ A x))).const_mul (1 / 2)
  have hee : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  refine h.congr_deriv ?_
  unfold green
  linear_combination (φ x) * hee

theorem L_green {φ : ℝ → ℝ} (hφ : Continuous φ) (A x : ℝ) : L (green φ A) x = φ x := by
  have h1 : deriv (green φ A) = green1 φ A := funext fun y => (hasDerivAt_green hφ A y).deriv
  unfold L
  rw [h1, (hasDerivAt_green1 hφ A x).deriv]
  ring

/-! ### Support -/

theorem Ip_eq_zero_of_lt {φ : ℝ → ℝ} {A : ℝ} (hA : ∀ y : ℝ, A < |y| → φ y = 0) {x : ℝ}
    (hx : x < -A) : Ip φ A x = 0 := by
  unfold Ip
  rw [← intervalIntegral.integral_zero (a := -A - 1) (b := x)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hy' : y < -A := by
    rcases Set.mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have : A < |y| := lt_of_lt_of_le (by linarith) (neg_le_abs y)
  simp [hA y this]

theorem Im_eq_zero_of_lt {φ : ℝ → ℝ} {A : ℝ} (hA : ∀ y : ℝ, A < |y| → φ y = 0) {x : ℝ}
    (hx : x < -A) : Im φ A x = 0 := by
  unfold Im
  rw [← intervalIntegral.integral_zero (a := -A - 1) (b := x)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hy' : y < -A := by
    rcases Set.mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have : A < |y| := lt_of_lt_of_le (by linarith) (neg_le_abs y)
  simp [hA y this]

theorem integral_eq_of_gt {F : ℝ → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hF : ∀ y : ℝ, A < |y| → F y = 0) {x : ℝ}
    (hx : A < x) : ∫ y in (-A - 1)..x, F y = ∫ y, F y := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  refine hF y ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with h | h
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
  · exact lt_of_lt_of_le (by linarith) (le_abs_self y)

theorem green_eq_zero {φ : ℝ → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ y : ℝ, A < |y| → φ y = 0)
    (hP : ∫ y : ℝ, φ y * Real.exp (y / 2) = 0) (hM : ∫ y : ℝ, φ y * Real.exp (-(y / 2)) = 0)
    {x : ℝ} (hx : A < |x|) : green φ A x = 0 := by
  unfold green
  rcases lt_abs.1 hx with h | h
  · have e1 : Ip φ A x = 0 := by
      unfold Ip
      rw [integral_eq_of_gt (F := fun y => φ y * Real.exp (y / 2)) hA0
        (fun y hy => by simp [hA y hy]) h, hP]
    have e2 : Im φ A x = 0 := by
      unfold Im
      rw [integral_eq_of_gt (F := fun y => φ y * Real.exp (-(y / 2))) hA0
        (fun y hy => by simp [hA y hy]) h, hM]
    rw [e1, e2]; ring
  · have h' : x < -A := by linarith
    rw [Ip_eq_zero_of_lt hA h', Im_eq_zero_of_lt hA h']; ring

theorem isTestFunction_green {φ : ℝ → ℝ} (hφ : IsTestFunction φ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y : ℝ, A < |y| → φ y = 0) (hP : ∫ y : ℝ, φ y * Real.exp (y / 2) = 0)
    (hM : ∫ y : ℝ, φ y * Real.exp (-(y / 2)) = 0) : IsTestFunction (green φ A) := by
  refine ⟨contDiff_green hφ.1 A, HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A))
    fun x hx => green_eq_zero hA0 hA hP hM ?_⟩
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
  · exact lt_of_lt_of_le h (le_abs_self x)

/-- **Inverting `∂² − ¼` on the window.** -/
theorem exists_antiderivative2 {φ : ℝ → ℝ} (hφ : IsTestFunction φ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y : ℝ, A < |y| → φ y = 0) (hP : ∫ y : ℝ, φ y * Real.exp (y / 2) = 0)
    (hM : ∫ y : ℝ, φ y * Real.exp (-(y / 2)) = 0) :
    ∃ χ : ℝ → ℝ, IsTestFunction χ ∧ (∀ y : ℝ, A < |y| → χ y = 0) ∧ ∀ x : ℝ, L χ x = φ x :=
  ⟨green φ A, isTestFunction_green hφ hA0 hA hP hM, fun _ hy => green_eq_zero hA0 hA hP hM hy,
    fun x => L_green hφ.1.continuous A x⟩

/-! ### Moments of the antiderivative -/

theorem integrable_cs_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hcs : HasCompactSupport f) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hcs.mul_right

/-- **Moment transfer.** `∫ (L χ) w = ∫ χ (L w)` for a test function `χ` and a smooth `w`
(two integrations by parts; the boundary terms vanish by compact support). -/
theorem moment_transfer {χ w : ℝ → ℝ} (hχ : IsTestFunction χ) (hw : ContDiff ℝ ∞ w) :
    ∫ x, L χ x * w x = ∫ x, χ x * L w x := by
  have hχ1 := isTestFunction_deriv hχ
  have hχ2 := isTestFunction_deriv hχ1
  have hw1 : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  have hw2 : ContDiff ℝ ∞ (deriv (deriv w)) := (contDiff_infty_iff_deriv.1 hw1).2
  have c0 := hχ.1.continuous
  have c1 := hχ1.1.continuous
  have c2 := hχ2.1.continuous
  have d0 := hw.continuous
  have d1 := hw1.continuous
  have d2 := hw2.continuous
  have dχ : ∀ x, HasDerivAt χ (deriv χ x) x := fun x =>
    ((contDiff_infty_iff_deriv.1 hχ.1).1 x).hasDerivAt
  have dχ1 : ∀ x, HasDerivAt (deriv χ) (deriv (deriv χ) x) x := fun x =>
    ((contDiff_infty_iff_deriv.1 hχ1.1).1 x).hasDerivAt
  have dw : ∀ x, HasDerivAt w (deriv w x) x := fun x =>
    ((contDiff_infty_iff_deriv.1 hw).1 x).hasDerivAt
  have dw1 : ∀ x, HasDerivAt (deriv w) (deriv (deriv w) x) x := fun x =>
    ((contDiff_infty_iff_deriv.1 hw1).1 x).hasDerivAt
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := deriv χ)
    (u' := deriv (deriv χ)) (v := w) (v' := deriv w) (fun x _ => dχ1 x) (fun x _ => dw x)
    (integrable_cs_mul c1 d1 hχ1.2) (integrable_cs_mul c2 d0 hχ2.2) (integrable_cs_mul c1 d0 hχ1.2)
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := χ) (u' := deriv χ)
    (v := deriv w) (v' := deriv (deriv w)) (fun x _ => dχ x) (fun x _ => dw1 x)
    (integrable_cs_mul c0 d2 hχ.2) (integrable_cs_mul c1 d1 hχ1.2) (integrable_cs_mul c0 d1 hχ.2)
  have I1 := integrable_cs_mul c2 d0 hχ2.2
  have I2 := integrable_cs_mul c0 d0 hχ.2
  have I3 := integrable_cs_mul c0 d2 hχ.2
  have e1 : ∫ x, L χ x * w x = (∫ x, deriv (deriv χ) x * w x) - (1 / 4) * ∫ x, χ x * w x := by
    have := integral_sub I1 (I2.const_mul (1 / 4))
    rw [MeasureTheory.integral_const_mul] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    unfold L
    ring
  have e2 : ∫ x, χ x * L w x = (∫ x, χ x * deriv (deriv w) x) - (1 / 4) * ∫ x, χ x * w x := by
    have := integral_sub I3 (I2.const_mul (1 / 4))
    rw [MeasureTheory.integral_const_mul] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    unfold L
    ring
  rw [e1, e2]
  have h1' : ∫ x, deriv χ x * deriv w x = -∫ x, deriv (deriv χ) x * w x := h1
  have h2' : ∫ x, χ x * deriv (deriv w) x = -∫ x, deriv χ x * deriv w x := h2
  linarith

/-- The weights `x e^{x/2}` and `x e^{−x/2}`. -/
noncomputable def wP (x : ℝ) : ℝ := x * Real.exp (x / 2)
noncomputable def wM (x : ℝ) : ℝ := x * Real.exp (-(x / 2))

theorem contDiff_wP : ContDiff ℝ ∞ wP := by unfold wP; fun_prop
theorem contDiff_wM : ContDiff ℝ ∞ wM := by unfold wM; fun_prop

theorem L_wP (x : ℝ) : L wP x = Real.exp (x / 2) := by
  have h1 : ∀ y : ℝ, HasDerivAt wP (1 * Real.exp (y / 2) + y * (Real.exp (y / 2) * (1 / 2))) y :=
    fun y => (hasDerivAt_id y).mul (hasDerivAt_exp_half y)
  have e1 : deriv wP = fun y => 1 * Real.exp (y / 2) + y * (Real.exp (y / 2) * (1 / 2)) :=
    funext fun y => (h1 y).deriv
  have h2 : HasDerivAt (fun y : ℝ => 1 * Real.exp (y / 2) + y * (Real.exp (y / 2) * (1 / 2)))
      (Real.exp (x / 2) * (1 / 2) + (1 * (Real.exp (x / 2) * (1 / 2)) +
        x * (Real.exp (x / 2) * (1 / 2) * (1 / 2)))) x := by
    have a := ((hasDerivAt_exp_half x).const_mul 1)
    have b := (hasDerivAt_id x).mul ((hasDerivAt_exp_half x).mul_const (1 / 2))
    exact (a.add b).congr_deriv (by simp only [id]; ring)
  unfold L
  rw [e1, h2.deriv]
  unfold wP
  ring

theorem L_wM (x : ℝ) : L wM x = -Real.exp (-(x / 2)) := by
  have h1 : ∀ y : ℝ, HasDerivAt wM
      (1 * Real.exp (-(y / 2)) + y * (Real.exp (-(y / 2)) * (-(1 / 2)))) y :=
    fun y => (hasDerivAt_id y).mul (hasDerivAt_exp_neg_half y)
  have e1 : deriv wM = fun y => 1 * Real.exp (-(y / 2)) + y * (Real.exp (-(y / 2)) * (-(1 / 2))) :=
    funext fun y => (h1 y).deriv
  have h2 : HasDerivAt (fun y : ℝ => 1 * Real.exp (-(y / 2)) + y * (Real.exp (-(y / 2)) * (-(1 / 2))))
      (Real.exp (-(x / 2)) * (-(1 / 2)) + (1 * (Real.exp (-(x / 2)) * (-(1 / 2))) +
        x * (Real.exp (-(x / 2)) * (-(1 / 2)) * (-(1 / 2))))) x := by
    have a := ((hasDerivAt_exp_neg_half x).const_mul 1)
    have b := (hasDerivAt_id x).mul ((hasDerivAt_exp_neg_half x).mul_const (-(1 / 2)))
    exact (a.add b).congr_deriv (by simp only [id]; ring)
  unfold L
  rw [e1, h2.deriv]
  unfold wM
  ring

/-- **Inverting `(∂² − ¼)²` on the window.** A test function `φ` on `[−A, A]` with the four moments
`∫ φ e^{±y/2} = 0` and `∫ φ y e^{±y/2} = 0` is `(∂² − ¼)² ψ` for a test function `ψ` on `[−A, A]`. -/
theorem exists_antiderivative4 {φ : ℝ → ℝ} (hφ : IsTestFunction φ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y : ℝ, A < |y| → φ y = 0) (hP : ∫ y : ℝ, φ y * Real.exp (y / 2) = 0)
    (hM : ∫ y : ℝ, φ y * Real.exp (-(y / 2)) = 0)
    (hP1 : ∫ y : ℝ, φ y * (y * Real.exp (y / 2)) = 0)
    (hM1 : ∫ y : ℝ, φ y * (y * Real.exp (-(y / 2))) = 0) :
    ∃ ψ : ℝ → ℝ, IsTestFunction ψ ∧ (∀ y : ℝ, A < |y| → ψ y = 0) ∧ ∀ x : ℝ, L (L ψ) x = φ x := by
  obtain ⟨χ, hχ, hχA, hLχ⟩ := exists_antiderivative2 hφ hA0 hA hP hM
  have eP : ∫ y : ℝ, χ y * Real.exp (y / 2) = 0 := by
    calc ∫ y : ℝ, χ y * Real.exp (y / 2) = ∫ y : ℝ, χ y * L wP y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only; rw [L_wP]
      _ = ∫ y : ℝ, L χ y * wP y := (moment_transfer hχ contDiff_wP).symm
      _ = ∫ y : ℝ, φ y * (y * Real.exp (y / 2)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only; rw [hLχ y]; rfl
      _ = 0 := hP1
  have eM : ∫ y : ℝ, χ y * Real.exp (-(y / 2)) = 0 := by
    have h : ∫ y : ℝ, χ y * L wM y = 0 := by
      calc ∫ y : ℝ, χ y * L wM y = ∫ y : ℝ, L χ y * wM y := (moment_transfer hχ contDiff_wM).symm
        _ = ∫ y : ℝ, φ y * (y * Real.exp (-(y / 2))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only; rw [hLχ y]; rfl
        _ = 0 := hM1
    have h' : ∫ y : ℝ, χ y * L wM y = -∫ y : ℝ, χ y * Real.exp (-(y / 2)) := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; rw [L_wM]; ring
    linarith
  obtain ⟨ψ, hψ, hψA, hLψ⟩ := exists_antiderivative2 hχ hA0 hχA eP eM
  refine ⟨ψ, hψ, hψA, fun x => ?_⟩
  have : L ψ = χ := funext hLψ
  rw [this]
  exact hLχ x

end GppPairingDensityGreen

#print axioms GppPairingDensityGreen.L_green
#print axioms GppPairingDensityGreen.exists_antiderivative2
#print axioms GppPairingDensityGreen.moment_transfer
#print axioms GppPairingDensityGreen.L_wP
#print axioms GppPairingDensityGreen.L_wM
#print axioms GppPairingDensityGreen.exists_antiderivative4
