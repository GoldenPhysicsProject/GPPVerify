/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfShift
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The `α = 1/2` threshold, layer 4: the logarithmic isometry `V : L²((0,∞)) → L²(ℝ)`

`(V f)(u) = e^{u/2} f(e^u)`. The change of variables `x = e^u` gives
`∫ |V f|² du = ∫_{(0,∞)} |f|² dx`, so `V` is a linear isometry, and
`V ∘ U_p = T_{p,1/2} ∘ V` for the dilation `(U_p g)(x) = g(p x)`.
-/

noncomputable section

namespace GppAlphaHalfLogMap

open MeasureTheory Set GppPhiG1Gram GppPhiG1Dilation GppAlphaHalfShift

/-- Change of variables `x = e^u`: `∫⁻ F(e^u) e^u du = ∫⁻_{(0,∞)} F`. -/
theorem lintegral_exp_change (F : ℝ → ENNReal) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * F (Real.exp u) ∂volume = ∫⁻ x, F x ∂μpos := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    (s := (Set.univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
  rw [Set.image_univ, Real.range_exp] at h
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _)] at h
  simpa [μpos] using h.symm

/-- `exp` is quasi-measure-preserving from Lebesgue measure on `ℝ` to `dx` on `(0,∞)`. -/
theorem qmp_exp : QuasiMeasurePreserving Real.exp volume μpos := by
  refine ⟨Real.measurable_exp, ?_⟩
  intro A hA
  set B : Set ℝ := toMeasurable μpos A with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : μpos B = 0 := by rw [hB, measure_toMeasurable]; exact hA
  have hpre : volume (Real.exp ⁻¹' B) = 0 := by
    have h1 := lintegral_exp_change (B.indicator (fun _ => (1 : ENNReal)))
    rw [lintegral_indicator_const hBm, hB0, mul_zero] at h1
    have hmeas : Measurable fun u : ℝ =>
        ENNReal.ofReal (Real.exp u) * B.indicator (fun _ => (1 : ENNReal)) (Real.exp u) :=
      (ENNReal.measurable_ofReal.comp Real.measurable_exp).mul
        ((measurable_const.indicator hBm).comp Real.measurable_exp)
    have h2 := (lintegral_eq_zero_iff hmeas).mp h1
    have h3 : ∀ᵐ u : ℝ ∂volume, u ∉ Real.exp ⁻¹' B := by
      filter_upwards [h2] with u hu hmem
      have hpos : ENNReal.ofReal (Real.exp u) ≠ 0 := by simp [Real.exp_pos]
      simp only [Pi.zero_apply] at hu
      rw [Set.indicator_of_mem (show Real.exp u ∈ B from hmem)] at hu
      simp [hpos] at hu
    exact measure_eq_zero_iff_ae_notMem.mpr h3
  refine nonpos_iff_eq_zero.mp ?_
  calc (volume.map Real.exp) A ≤ (volume.map Real.exp) B :=
        measure_mono (subset_toMeasurable _ _)
    _ = 0 := by rw [Measure.map_apply Real.measurable_exp hBm]; exact hpre
    _ ≤ 0 := le_rfl

/-- The pointwise formula `(V f)(u) = e^{u/2} f(e^u)`. -/
def vFn (f : H) : ℝ → ℂ := fun u => ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)

theorem aestronglyMeasurable_vFn (f : H) : AEStronglyMeasurable (vFn f) volume := by
  have hf : AEStronglyMeasurable (f : ℝ → ℂ) μpos := Lp.aestronglyMeasurable f
  have hc : Continuous fun u : ℝ => ((Real.exp (u / 2) : ℝ) : ℂ) := by fun_prop
  exact hc.aestronglyMeasurable.mul (hf.comp_quasiMeasurePreserving qmp_exp)

theorem eLpNorm_vFn (f : H) : eLpNorm (vFn f) 2 volume = eLpNorm (f : ℝ → ℂ) 2 μpos := by
  have hf : AEStronglyMeasurable (f : ℝ → ℂ) μpos := Lp.aestronglyMeasurable f
  have hV := aestronglyMeasurable_vFn f
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  rw [← lintegral_exp_change]
  refine lintegral_congr fun u => ?_
  simp only [vFn, enorm_mul]
  simp only [ENNReal.rpow_two]
  rw [mul_pow]
  congr 1
  rw [show ‖((Real.exp (u / 2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (Real.exp (u / 2)) by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
    ← ENNReal.ofReal_pow
    (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring
  all_goals first | exact hf | exact hV

theorem memLp_vFn (f : H) : MemLp (vFn f) 2 volume :=
  by
    show eLpNorm (vFn f) 2 volume < ⊤
    rw [eLpNorm_vFn]
    exact Lp.eLpNorm_lt_top f

/-- `V f` as an element of `L²(ℝ)`. -/
def vL (f : H) : L2R := (memLp_vFn f).toLp (vFn f)

theorem vL_ae (f : H) : (vL f : ℝ → ℂ) =ᵐ[volume] vFn f := MemLp.coeFn_toLp _

theorem vFn_add_ae (f g : H) :
    vFn (f + g) =ᵐ[volume] vFn f + vFn g := by
  have h := qmp_exp.ae_eq_comp (Lp.coeFn_add f g)
  filter_upwards [h] with u hu
  simp only [vFn, Pi.add_apply, Function.comp] at hu ⊢
  rw [hu, mul_add]

theorem vFn_smul_ae (c : ℂ) (f : H) : vFn (c • f) =ᵐ[volume] c • vFn f := by
  have h := qmp_exp.ae_eq_comp (Lp.coeFn_smul c f)
  filter_upwards [h] with u hu
  simp only [vFn, Pi.smul_apply, Function.comp, smul_eq_mul] at hu ⊢
  rw [hu]; ring

/-- **The logarithmic isometry** `V : L²((0,∞)) → L²(ℝ)`, `(V f)(u) = e^{u/2} f(e^u)`. -/
def V : H →ₗᵢ[ℂ] L2R where
  toFun := vL
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [vL_ae (f + g), vL_ae f, vL_ae g, vFn_add_ae f g, Lp.coeFn_add (vL f) (vL g)]
      with u h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [vL_ae (c • f), vL_ae f, vFn_smul_ae c f, Lp.coeFn_smul c (vL f)]
      with u h1 h2 h3 h4
    rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2]
  norm_map' f := by
    change ‖vL f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (vL_ae f), eLpNorm_vFn]

theorem V_ae (f : H) : (V f : ℝ → ℂ) =ᵐ[volume] vFn f := vL_ae f

/-- **`V` intertwines the dilation with the half-weight spread:**
`V (U_p g) = T_{p,1/2} (V g)`. -/
theorem V_U (p : ℕ+) (g : H) : V (U p g) = spread (1 / 2) p (V g) := by
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := posR' p
  refine Lp.ext ?_
  have h1 := V_ae (U p g)
  have h2 := qmp_exp.ae_eq_comp (U_ae p g)
  have h3 : (shift (Real.log ((p : ℕ) : ℝ)) (V g) : ℝ → ℂ) =ᵐ[volume]
      fun u => (V g : ℝ → ℂ) (u + Real.log ((p : ℕ) : ℝ)) := shift_ae _ _
  have h4 := (measurePreserving_add_right volume (Real.log ((p : ℕ) : ℝ))).quasiMeasurePreserving.ae
    (V_ae g)
  have h5 := Lp.coeFn_smul (((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (shift (Real.log ((p : ℕ) : ℝ)) (V g))
  rw [spread_apply]
  filter_upwards [h1, h2, h3, h4, h5] with u e1 e2 e3 e4 e5
  rw [e1, e5, Pi.smul_apply, e3, e4]
  simp only [vFn, Function.comp] at e2 ⊢
  rw [e2, smul_eq_mul]
  have hexp : Real.exp ((u + Real.log ((p : ℕ) : ℝ)) / 2) =
      Real.exp (u / 2) * ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [add_div, Real.exp_add, Real.rpow_def_of_pos hp]
    congr 2
    ring
  have hexp2 : Real.exp (u + Real.log ((p : ℕ) : ℝ)) = ((p : ℕ) : ℝ) * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hp, mul_comm]
  rw [hexp, hexp2]
  have hneg : ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]; simp
  have hn : ((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by exact_mod_cast hneg
  push_cast at hn ⊢
  linear_combination (-(Complex.exp ((u : ℂ) / 2) * (g : ℝ → ℂ) (((p : ℕ) : ℝ) * Real.exp u))) * hn

end GppAlphaHalfLogMap
