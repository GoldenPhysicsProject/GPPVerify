/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Norm
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# `Φ_{g₁}`, layer 4: the bounded operators `T` and `Φ = T†`

Let `H = L²((0,∞), dx)` and `ℓ² = ℓ²(ℕ₊)`. The analysis operator
`T : H → ℓ²`, `(T h)(n) = ⟪g_n, h⟫`, is a bounded linear map of norm at most
`√C`, `C = Γ(1/4)² / (4 √π)`; the spread-dilation operator is its adjoint
`Φ = T† : ℓ² → H`, with `Φ e_n = g_n`.

This module proves exactly: `T` is a well-defined bounded linear map,
`‖T‖ ≤ √C`, `‖Φ‖ ≤ √C`, `⟪Φ a, h⟫ = ⟪a, T h⟫`, and `Φ e_n = g_n`.
-/

noncomputable section

namespace GppPhiG1Operator

open GppPhiG1Gram GppPhiG1Schur GppPhiG1Norm MeasureTheory

/-- The sequence space `ℓ²(ℕ₊)`. -/
abbrev L2seq : Type := lp (fun _ : ℕ+ => ℂ) 2

theorem schurC_nonneg : 0 ≤ schurC := by
  unfold schurC
  have : 0 ≤ Real.Gamma (1 / 4) ^ 2 := sq_nonneg _
  positivity

/-- Bessel-type finite bound: `∑_{n∈S} |⟪g_n,h⟫|² ≤ C ‖h‖²`. -/
theorem sum_sq_inner_le (S : Finset ℕ+) (h : H) :
    ∑ n ∈ S, ‖inner ℂ (gL n) h‖ ^ 2 ≤ schurC * ‖h‖ ^ 2 := by
  set b : ℕ+ → ℂ := fun n => inner ℂ (gL n) h with hb
  set X : ℝ := ∑ n ∈ S, ‖b n‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun n _ => sq_nonneg _
  set v : H := ∑ n ∈ S, b n • gL n with hv
  have h1 : inner ℂ v h = (X : ℂ) := by
    rw [hv, sum_inner, hX]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_left]
    simp only [hb]
    exact Complex.conj_mul' _
  have h2 : X ≤ ‖v‖ * ‖h‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v h
    rw [h1] at this
    simpa [abs_of_nonneg hX0] using this
  have h3 : ‖v‖ ^ 2 ≤ schurC * X := norm_sq_sum_le S b
  by_cases hX1 : X = 0
  · change X ≤ _
    rw [hX1]
    exact mul_nonneg schurC_nonneg (sq_nonneg _)
  · have hXpos : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hX1)
    have h4 : X ^ 2 ≤ (‖v‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ hX0 h2 2
    have h5 : X ^ 2 ≤ schurC * X * ‖h‖ ^ 2 := by
      calc X ^ 2 ≤ (‖v‖ * ‖h‖) ^ 2 := h4
        _ = ‖v‖ ^ 2 * ‖h‖ ^ 2 := by ring
        _ ≤ schurC * X * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have : X * X ≤ (schurC * ‖h‖ ^ 2) * X := by nlinarith
    exact le_of_mul_le_mul_right this hXpos

theorem memℓp_analysis (h : H) :
    Memℓp (fun n : ℕ+ => inner ℂ (gL n) h) 2 := by
  refine memℓp_gen' (C := schurC * ‖h‖ ^ 2) fun S => ?_
  simpa using sum_sq_inner_le S h

/-- The analysis map `h ↦ (⟪g_n, h⟫)_n` into `ℓ²`. -/
def analysisFn (h : H) : L2seq := ⟨fun n : ℕ+ => inner ℂ (gL n) h, memℓp_analysis h⟩

theorem analysisFn_apply (h : H) (n : ℕ+) : analysisFn h n = inner ℂ (gL n) h := rfl

theorem norm_analysisFn_le (h : H) : ‖analysisFn h‖ ≤ Real.sqrt schurC * ‖h‖ := by
  have hsq : ‖analysisFn h‖ ^ 2 ≤ schurC * ‖h‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (analysisFn h)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    rw [this]
    refine Real.tsum_le_of_sum_le (fun n => sq_nonneg _) ?_
    intro S
    simpa [analysisFn_apply] using sum_sq_inner_le S h
  have h0 : 0 ≤ Real.sqrt schurC * ‖h‖ := by positivity
  refine abs_le_of_sq_le_sq' ?_ h0 |>.2
  rw [mul_pow, Real.sq_sqrt schurC_nonneg]
  exact hsq

/-- The analysis operator `T : H →L[ℂ] ℓ²`, `(T h)(n) = ⟪g_n, h⟫`. -/
def T : H →L[ℂ] L2seq :=
  LinearMap.mkContinuous
    { toFun := analysisFn
      map_add' := fun x y => by
        ext n
        simp [analysisFn_apply, inner_add_right]
      map_smul' := fun c x => by
        ext n
        simp [analysisFn_apply, inner_smul_right] }
    (Real.sqrt schurC) norm_analysisFn_le

theorem T_apply (h : H) (n : ℕ+) : T h n = inner ℂ (gL n) h := rfl

theorem norm_T_le : ‖T‖ ≤ Real.sqrt schurC :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- **The spread-dilation operator** `Φ = T† : ℓ² → H`. -/
def Phi : L2seq →L[ℂ] H := ContinuousLinearMap.adjoint T

theorem norm_Phi_le : ‖Phi‖ ≤ Real.sqrt schurC := by
  have : ‖Phi‖ = ‖T‖ := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := L2seq)).norm_map T
  rw [this]
  exact norm_T_le

theorem inner_Phi (a : L2seq) (h : H) : inner ℂ (Phi a) h = inner ℂ a (T h) :=
  ContinuousLinearMap.adjoint_inner_left T h a

/-- `Φ e_n = g_n`. -/
theorem Phi_single (n : ℕ+) : Phi (lp.single 2 n (1 : ℂ)) = gL n := by
  apply ext_inner_right ℂ
  intro h
  rw [inner_Phi, lp.inner_single_left, T_apply]
  simp

end GppPhiG1Operator
