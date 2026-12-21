/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Intertwine

/-!
# `Φ_{g₁}`, layer 9: the concrete adjoint `U_p† h = p⁻¹ h(·/p)`

The adjoint of the dilation `U_p` on `H = L²((0,∞), dx)` is the contracted inverse
dilation `(U_p† h)(x) = p⁻¹ h(x / p)`. The change of variables is the pushforward
identity `map (p ·) (dx|_{(0,∞)}) = p⁻¹ · dx|_{(0,∞)}` of layer 5.
-/

noncomputable section

namespace GppPhiG1AdjointFormula

open GppPhiG1Gram GppPhiG1Dilation MeasureTheory Set

theorem inner_U_eq {p : ℝ} (hp : 0 < p) (g h : H) :
    inner ℂ (Ugen hp g) h = ((p⁻¹ : ℝ) : ℂ) * inner ℂ g (Ugen (inv_pos.mpr hp) h) := by
  have hpi : 0 < p⁻¹ := inv_pos.mpr hp
  rw [L2.inner_def, L2.inner_def]
  set F : ℝ → ℂ := fun y => inner ℂ ((g : ℝ → ℂ) y) ((h : ℝ → ℂ) (p⁻¹ * y)) with hF
  have hFm : AEStronglyMeasurable F μpos := by
    refine (Lp.aestronglyMeasurable g).inner ?_
    exact (Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving (qmp_dil hpi)
  have hFm' : AEStronglyMeasurable F (μpos.map (fun x : ℝ => p * x)) := by
    rw [map_dil hp]
    exact hFm.smul_measure _
  have hf : AEMeasurable (fun x : ℝ => p * x) μpos := (measurable_const_mul p).aemeasurable
  -- left side as `∫ F (p x)`
  have h1 : ∫ x, inner ℂ ((Ugen hp g : H) x) ((h : ℝ → ℂ) x) ∂μpos = ∫ x, F (p * x) ∂μpos := by
    refine integral_congr_ae ?_
    filter_upwards [dilL_ae hp g] with x hx
    show inner ℂ ((dilL hp g : H) x) _ = _
    rw [hx]
    simp only [hF, dilFn]
    rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  -- right side as `∫ F`
  have h2 : ∫ x, inner ℂ ((g : ℝ → ℂ) x) ((Ugen hpi h : H) x) ∂μpos = ∫ x, F x ∂μpos := by
    refine integral_congr_ae ?_
    filter_upwards [dilL_ae hpi h] with x hx
    show inner ℂ _ ((dilL hpi h : H) x) = _
    rw [hx]
    rfl
  rw [h1, h2]
  have h3 : ∫ x, F (p * x) ∂μpos = ∫ y, F y ∂(μpos.map (fun x : ℝ => p * x)) :=
    (integral_map hf hFm').symm
  rw [h3, map_dil hp, integral_smul_measure, ENNReal.toReal_ofReal hpi.le]
  simp

/-- **The adjoint of the dilation.** `U_p† = p⁻¹ · U_{1/p}`. -/
theorem U_adjoint (p : ℕ+) :
    ContinuousLinearMap.adjoint (U p) =
      ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • Ugen (inv_pos.mpr (posR p)) := by
  ext1 h
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_right]
  exact inner_U_eq (posR p) g h

/-- The adjoint acts by `(U_p† h)(x) = p⁻¹ · h(x / p)` almost everywhere. -/
theorem U_adjoint_ae (p : ℕ+) (h : H) :
    (ContinuousLinearMap.adjoint (U p) h : ℝ → ℂ) =ᵐ[μpos]
      fun x => ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * (h : ℝ → ℂ) (x / ((p : ℕ) : ℝ)) := by
  rw [U_adjoint]
  filter_upwards [Lp.coeFn_smul ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) (Ugen (inv_pos.mpr (posR p)) h),
    dilL_ae (inv_pos.mpr (posR p)) h] with x h1 h2
  show ((((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • Ugen (inv_pos.mpr (posR p)) h : H) : ℝ → ℂ) x = _
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h3 : (Ugen (inv_pos.mpr (posR p)) h : ℝ → ℂ) x = (h : ℝ → ℂ) (((p : ℕ) : ℝ)⁻¹ * x) := h2
  rw [h3, inv_mul_eq_div]

end GppPhiG1AdjointFormula
