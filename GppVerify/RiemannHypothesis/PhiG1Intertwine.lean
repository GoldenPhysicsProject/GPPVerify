/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Operator
import GppVerify.RiemannHypothesis.PhiG1Dilation

/-!
# `Φ_{g₁}`, layer 6: decimation, spread, and the intertwinings

* `D_p : ℓ² → ℓ²`, `(D_p a)(n) = a(p n)`, a contraction.
* `C_p = D_p†` is the spread: `C_p e_m = e_{pm}`, `(C_p a)(p n) = a n`, and
  `(C_p a)(m) = 0` when `p ∤ m`.
* `T ∘ U_p† = D_p ∘ T` (the adjoint form of the intertwining), and
  `Φ ∘ C_p = U_p ∘ Φ`, for every positive integer `p`.
-/

noncomputable section

namespace GppPhiG1Intertwine

open GppPhiG1Gram GppPhiG1Operator GppPhiG1Dilation MeasureTheory

/-- Decimation of coefficient sequences: `(D_p a)(n) = a(p n)`. -/
def decimFn (p : ℕ+) (a : L2seq) : L2seq :=
  ⟨fun n => a (p * n), by
    refine memℓp_gen' (C := ‖a‖ ^ 2) fun S => ?_
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a (S.image (fun n => p * n))
    rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel hxy)] at h
    simpa using h⟩

theorem decimFn_apply (p : ℕ+) (a : L2seq) (n : ℕ+) : decimFn p a n = a (p * n) := rfl

theorem norm_decimFn_le (p : ℕ+) (a : L2seq) : ‖decimFn p a‖ ≤ 1 * ‖a‖ := by
  have hsq : ‖decimFn p a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (decimFn p a)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]
    refine Real.tsum_le_of_sum_le (fun n => sq_nonneg _) fun S => ?_
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a (S.image (fun n => p * n))
    rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel hxy)] at h
    simpa [decimFn_apply] using h
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- The decimation operator `D_p : ℓ² →L[ℂ] ℓ²`. -/
def D (p : ℕ+) : L2seq →L[ℂ] L2seq :=
  LinearMap.mkContinuous
    { toFun := decimFn p
      map_add' := fun x y => by ext n; simp [decimFn_apply]
      map_smul' := fun c x => by ext n; simp [decimFn_apply] }
    1 (norm_decimFn_le p)

theorem D_apply (p : ℕ+) (a : L2seq) (n : ℕ+) : D p a n = a (p * n) := rfl

/-- The spread `C_p = D_p†`. -/
def C (p : ℕ+) : L2seq →L[ℂ] L2seq := ContinuousLinearMap.adjoint (D p)

theorem D_single_mul (p n : ℕ+) : D p (lp.single 2 (p * n) (1 : ℂ)) = lp.single 2 n 1 := by
  ext k
  simp only [D_apply, lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · have : p * k ≠ p * n := fun e => h (mul_left_cancel e)
    simp [h, this]

theorem D_single_of_not_dvd (p m : ℕ+) (h : ¬ p ∣ m) : D p (lp.single 2 m (1 : ℂ)) = 0 := by
  ext k
  have : p * k ≠ m := fun e => h ⟨k, e.symm⟩
  simp [D_apply, lp.single_apply, this]

/-- `C_p e_m = e_{pm}`. -/
theorem C_single (p m : ℕ+) : C p (lp.single 2 m (1 : ℂ)) = lp.single 2 (p * m) 1 := by
  apply ext_inner_right ℂ
  intro a
  rw [C, ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, lp.inner_single_left]
  rfl

/-- The spread places `a n` at index `p n`: `(C_p a)(p n) = a n`. -/
theorem C_apply_mul (p n : ℕ+) (a : L2seq) : C p a (p * n) = a n := by
  have h : inner ℂ (lp.single 2 (p * n) (1 : ℂ)) (C p a) = inner ℂ (lp.single 2 n (1 : ℂ)) a := by
    rw [C, ContinuousLinearMap.adjoint_inner_right, D_single_mul]
  rw [lp.inner_single_left, lp.inner_single_left] at h
  simpa using h

/-- The spread vanishes off the multiples of `p`. -/
theorem C_apply_of_not_dvd (p m : ℕ+) (h : ¬ p ∣ m) (a : L2seq) : C p a m = 0 := by
  have h' : inner ℂ (lp.single 2 m (1 : ℂ)) (C p a) = 0 := by
    rw [C, ContinuousLinearMap.adjoint_inner_right, D_single_of_not_dvd p m h]
    simp
  rw [lp.inner_single_left] at h'
  simpa using h'

/-- **Adjoint form of the intertwining.** `T ∘ U_p† = D_p ∘ T`, for every positive
integer `p`. -/
theorem T_comp_U_adjoint (p : ℕ+) :
    T.comp (ContinuousLinearMap.adjoint (U p)) = (D p).comp T := by
  ext h n
  simp only [ContinuousLinearMap.comp_apply, T_apply, D_apply]
  rw [ContinuousLinearMap.adjoint_inner_right, U_gL]

/-- **The intertwining `Φ ∘ C_p = U_p ∘ Φ`**, for every positive integer `p`. -/
theorem Phi_comp_C (p : ℕ+) : Phi.comp (C p) = (U p).comp Phi := by
  apply (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := L2seq) (F := H)).injective
  have h1 : ContinuousLinearMap.adjoint (Phi.comp (C p)) = (D p).comp T := by
    rw [ContinuousLinearMap.adjoint_comp, C, ContinuousLinearMap.adjoint_adjoint, Phi,
      ContinuousLinearMap.adjoint_adjoint]
  have h2 : ContinuousLinearMap.adjoint ((U p).comp Phi) = T.comp (ContinuousLinearMap.adjoint (U p)) := by
    rw [ContinuousLinearMap.adjoint_comp, Phi, ContinuousLinearMap.adjoint_adjoint]
  show ContinuousLinearMap.adjoint (Phi.comp (C p)) = ContinuousLinearMap.adjoint ((U p).comp Phi)
  rw [h1, h2, T_comp_U_adjoint]

end GppPhiG1Intertwine
