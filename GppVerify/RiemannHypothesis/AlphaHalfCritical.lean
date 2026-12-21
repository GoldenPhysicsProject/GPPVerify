/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfLogMap
import GppVerify.RiemannHypothesis.PhiG1Summary
import Mathlib.Analysis.PSeries

/-!
# The `α = 1/2` threshold, layer 5: the critical intertwiner `W = V ∘ Φ_{g₁}`

At the critical weight `α = 1/2` the operator `W = V ∘ Φ : ℓ²(ℕ₊) → L²(ℝ)` is a bounded,
strictly injective intertwiner `W C_p = T_{p,1/2} W` (every prime `p`, indeed every positive
integer `p`) with `‖W‖ ≤ √C`, `C = Γ(1/4)²/(4√π)`, and it is not Hilbert–Schmidt:
`∑_n ‖W e_n‖² = ∑_n 1/(2√2 n) = ∞`. On `L²(ℝ)` its columns are
`(W e_n)(u) = e^{u/2} e^{-π n² e^{2u}}`.
-/

noncomputable section

namespace GppAlphaHalfCritical

open MeasureTheory GppPhiG1Gram GppPhiG1Operator GppPhiG1Intertwine GppPhiG1Dilation
  GppPhiG1Injective GppPhiG1Boundaries GppPhiG1Schur GppAlphaHalfShift GppAlphaHalfLogMap

/-- **The critical intertwiner** `W = V ∘ Φ`. -/
def W : L2seq →L[ℂ] L2R := V.toContinuousLinearMap.comp Phi

theorem W_apply (a : L2seq) : W a = V (Phi a) := rfl

theorem norm_W_apply (a : L2seq) : ‖W a‖ = ‖Phi a‖ := (V.norm_map _)

/-- `W` intertwines `C_p` with `T_{p,1/2}` for every positive integer `p`, in particular for
every prime. -/
theorem W_isIntertwiner : IsIntertwiner (1 / 2) W := by
  intro p _
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [ContinuousLinearMap.comp_apply, W_apply]
  rw [show Phi (C p a) = U p (Phi a) from congrArg (fun T => T a) (Phi_comp_C p), V_U]

/-- The exact Schur-bound norm estimate `‖W‖ ≤ √C`. -/
theorem norm_W_le : ‖W‖ ≤ Real.sqrt schurC := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun a => ?_
  rw [norm_W_apply]
  exact (Phi.le_opNorm a).trans (mul_le_mul_of_nonneg_right norm_Phi_le (norm_nonneg _))

/-- **Strict injectivity.** -/
theorem W_injective : Function.Injective W := fun _ _ h =>
  Phi_injective (V.injective h)

/-- The columns of `W` are `(W e_n)(u) = e^{u/2} e^{-π n² e^{2u}}`. -/
theorem W_e_ae (n : ℕ+) :
    (W (e n) : ℝ → ℂ) =ᵐ[volume] fun u =>
      ((Real.exp (u / 2) : ℝ) : ℂ) *
        ((Real.exp (-(Real.pi * ((n : ℕ) : ℝ) ^ 2 * Real.exp u ^ 2)) : ℝ) : ℂ) := by
  rw [W_apply, show e n = lp.single 2 n (1 : ℂ) from rfl, Phi_single]
  have h1 := V_ae (gL n)
  have h2 := qmp_exp.ae_eq_comp (gL_ae n)
  filter_upwards [h1, h2] with u e1 e2
  simp only [vFn, Function.comp, gaussFn] at e1 e2 ⊢
  rw [e1, e2]

/-- `‖W e_n‖² = 1 / (2 √(2 n²))`. -/
theorem norm_W_e_sq (n : ℕ+) :
    ‖W (e n)‖ ^ 2 = 1 / (2 * Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
  rw [norm_W_apply]
  exact norm_gL_sq n ▸ by rw [show e n = lp.single 2 n (1 : ℂ) from rfl, Phi_single]

/-- **Not Hilbert–Schmidt**: `∑_n ‖W e_n‖² = ∞`. -/
theorem W_not_summable : ¬ Summable fun n : ℕ+ => ‖W (e n)‖ ^ 2 := by
  intro hs
  have hform : ∀ n : ℕ+, ‖W (e n)‖ ^ 2 = (1 / (2 * Real.sqrt 2)) * (1 / ((n : ℕ) : ℝ)) := by
    intro n
    rw [norm_W_e_sq]
    have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := posR' n
    have : Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2) = Real.sqrt 2 * ((n : ℕ) : ℝ) := by
      rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hn.le]
    rw [this]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
  have hs' : Summable fun n : ℕ+ => 1 / ((n : ℕ) : ℝ) := by
    have h2 : Summable fun n : ℕ+ => (2 * Real.sqrt 2) * ‖W (e n)‖ ^ 2 := hs.mul_left _
    refine h2.congr fun n => ?_
    rw [hform n]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
  have h3 : Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ)) := by
    have := hs'.comp_injective Nat.succPNat_injective
    refine this.congr fun k => ?_
    simp [Function.comp, Nat.succPNat_coe]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

end GppAlphaHalfCritical
