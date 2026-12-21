/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Gram
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# `Φ_{g₁}`, layer 5: the dilation operator `U_p` on `L²((0,∞), dx)`

`(U_p g)(x) = g(p x)` for `p > 0`. Dilation by `p` rescales Lebesgue measure on the
half-line by `p⁻¹`, so `U_p` is a bounded operator with `‖U_p g‖ = p^{-1/2} ‖g‖`.
This module builds `U_p` as a concrete continuous linear map on
`H = Lp ℂ 2 (volume.restrict (Ioi 0))`, proves the norm identity, and checks
`U_p g_n = g_{pn}` on the Gaussian family.
-/

noncomputable section

namespace GppPhiG1Dilation

open GppPhiG1Gram MeasureTheory Set Real

/-- Dilation `x ↦ p x` pushes `dx|_{(0,∞)}` to `p⁻¹ · dx|_{(0,∞)}`. -/
theorem map_dil {p : ℝ} (hp : 0 < p) :
    μpos.map (fun x : ℝ => p * x) = ENNReal.ofReal p⁻¹ • μpos := by
  have hm : Measurable (fun x : ℝ => p * x) := measurable_const_mul p
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]
  have e : (fun x : ℝ => p * x) ⁻¹' A ∩ Ioi 0 = (fun x : ℝ => p * x) ⁻¹' (A ∩ Ioi 0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left hp]
  rw [e, ← Measure.map_apply hm (hA.inter measurableSet_Ioi), Real.map_volume_mul_left hp.ne',
    Measure.smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr hp)]

theorem qmp_dil {p : ℝ} (hp : 0 < p) :
    QuasiMeasurePreserving (fun x : ℝ => p * x) μpos μpos :=
  ⟨measurable_const_mul p, by
    rw [map_dil hp]
    exact Measure.smul_absolutelyContinuous⟩

/-- The dilated function `x ↦ g (p x)`. -/
def dilFn (p : ℝ) (g : H) : ℝ → ℂ := fun x => (g : ℝ → ℂ) (p * x)

/-- The `L²`-seminorm identity for dilation: `‖g(p ·)‖₂ = (p⁻¹)^{1/2} ‖g‖₂`. -/
theorem eLpNorm_dil {p : ℝ} (hp : 0 < p) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g μpos) :
    eLpNorm (fun x => g (p * x)) 2 μpos = ENNReal.ofReal p⁻¹ ^ (1 / (2 : ℝ)) * eLpNorm g 2 μpos := by
  have hm : AEMeasurable (fun x : ℝ => p * x) μpos := (measurable_const_mul p).aemeasurable
  have h1 : AEStronglyMeasurable g (μpos.map (fun x : ℝ => p * x)) := by
    rw [map_dil hp]
    exact hg.smul_measure _
  have h2 := eLpNorm_map_measure (p := 2) h1 hm
  rw [map_dil hp, eLpNorm_smul_measure_of_ne_top (by norm_num) g _ hg] at h2
  simpa [Function.comp_def] using h2.symm

theorem memLp_dilFn {p : ℝ} (hp : 0 < p) (g : H) : MemLp (dilFn p g) 2 μpos := by
  have h := eLpNorm_dil hp (Lp.aestronglyMeasurable g)
  have hlt : eLpNorm (dilFn p g) 2 μpos < ⊤ := by
    show eLpNorm (fun x => (g : ℝ → ℂ) (p * x)) 2 μpos < ⊤
    rw [h]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_lt_top g)
  exact hlt

/-- `g ↦ g(p ·)` as an element of `H`. -/
def dilL {p : ℝ} (hp : 0 < p) (g : H) : H := (memLp_dilFn hp g).toLp (dilFn p g)

theorem dilL_ae {p : ℝ} (hp : 0 < p) (g : H) : (dilL hp g : ℝ → ℂ) =ᵐ[μpos] dilFn p g :=
  MemLp.coeFn_toLp _

theorem dilL_add {p : ℝ} (hp : 0 < p) (g₁ g₂ : H) :
    dilL hp (g₁ + g₂) = dilL hp g₁ + dilL hp g₂ := by
  apply Lp.ext
  filter_upwards [dilL_ae hp (g₁ + g₂), dilL_ae hp g₁, dilL_ae hp g₂,
    Lp.coeFn_add (dilL hp g₁) (dilL hp g₂),
    (qmp_dil hp).ae_eq_comp (Lp.coeFn_add g₁ g₂)] with x ha hb hc hd he
  rw [ha, hd]
  simp only [Pi.add_apply, hb, hc]
  have := he
  simp only [Function.comp_apply, Pi.add_apply] at this
  simpa [dilFn] using this

theorem dilL_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (g : H) : dilL hp (c • g) = c • dilL hp g := by
  apply Lp.ext
  filter_upwards [dilL_ae hp (c • g), dilL_ae hp g, Lp.coeFn_smul c (dilL hp g),
    (qmp_dil hp).ae_eq_comp (Lp.coeFn_smul c g)] with x ha hb hd he
  rw [ha, hd]
  simp only [Pi.smul_apply, hb]
  have := he
  simp only [Function.comp_apply, Pi.smul_apply] at this
  simpa [dilFn] using this

/-- **Exact scaling of the dilation.** `‖U_p g‖ = (p⁻¹)^{1/2} ‖g‖`. -/
theorem norm_dilL {p : ℝ} (hp : 0 < p) (g : H) : ‖dilL hp g‖ = (p⁻¹) ^ (1 / (2 : ℝ)) * ‖g‖ := by
  rw [dilL, Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_dil hp (Lp.aestronglyMeasurable g)
  have h' : eLpNorm (dilFn p g) 2 μpos = ENNReal.ofReal p⁻¹ ^ (1 / (2 : ℝ)) * eLpNorm g 2 μpos := h
  rw [h', ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (inv_pos.mpr hp).le]

/-- The dilation operator `U_p : H →L[ℂ] H`, `(U_p g)(x) = g(p x)`. -/
def Ugen {p : ℝ} (hp : 0 < p) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := dilL hp
      map_add' := dilL_add hp
      map_smul' := dilL_smul hp }
    ((p⁻¹) ^ (1 / (2 : ℝ))) (fun g => (norm_dilL hp g).le)

theorem Ugen_apply {p : ℝ} (hp : 0 < p) (g : H) : Ugen hp g = dilL hp g := rfl

theorem posR (p : ℕ+) : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.pos

/-- The dilation `U_p` for a positive integer `p`. -/
def U (p : ℕ+) : H →L[ℂ] H := Ugen (posR p)

theorem U_ae (p : ℕ+) (g : H) :
    (U p g : ℝ → ℂ) =ᵐ[μpos] fun x => (g : ℝ → ℂ) (((p : ℕ) : ℝ) * x) :=
  dilL_ae (posR p) g

theorem norm_U (p : ℕ+) (g : H) :
    ‖U p g‖ = (((p : ℕ) : ℝ)⁻¹) ^ (1 / (2 : ℝ)) * ‖g‖ := norm_dilL (posR p) g

/-- `U_p g_n = g_{pn}` on the Gaussian family. -/
theorem U_gL (p n : ℕ+) : U p (gL n) = gL (p * n) := by
  apply Lp.ext
  filter_upwards [U_ae p (gL n), gL_ae n, gL_ae (p * n),
    (qmp_dil (posR p)).ae_eq_comp (gL_ae n)] with x h1 h2 h3 h4
  rw [h1, h3]
  have h5 := h4
  simp only [Function.comp_apply] at h5
  rw [h5]
  unfold gaussFn
  congr 2
  push_cast
  ring

end GppPhiG1Dilation
