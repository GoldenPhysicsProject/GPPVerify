/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone; statement from Flint (D6))
-/
import GppVerify.RiemannHypothesis.WindowCancellation
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity

/-!
# Flint's window-class crossing: the function `C(a) = pole(a) + arch_neg(a)`

Flint's window-class programme (bridge Week 27: her filing `6566c83f`, audited PASS with one
scoping correction at `314ecfa4`, relayed to the formalization lane the same day) measured,
for the raw bump family `h_a(x) = exp(-1/(1 - (x/a)^2))` on `|x| < a`, zero outside (her
bench scripts `gaussian_window_family_scan.py` and `gaussian_window_crossing_refine.py`,
GPPDiscovery6 `fb63de06`), the decomposition of the explicit-formula right side into

* `pole(a) = 2 ∫ h_a(x) cosh(x/2) dx` — the tree's `poleTerm (flintBump a)`, and
* `arch_neg(a) = (1/π) ∫₀^{t₀} ĥ_a(t) ρ̄(t) dt`, `ĥ_a(t) = ∫ h_a(x) cos(tx) dx`,

and found `C(a) := pole(a) + arch_neg(a)` negative at every evaluated radius
`a ≤ 0.6175` (`C(0.6175) = -4.65e-5`) and positive at every evaluated radius
`a ≥ 0.61875` (`C(0.61875) = +1.93e-4`), with the crossing radius in
`a* ∈ [0.6175, 0.61875]`: the pole/negative-`ρ̄` cancellation on this family is a two-sided
sign statement about `a*`, and a one-signed version is false. The analytic half — on the
pole-killed class the negative part is strictly negative and the pole term supplies nothing
against it — is `WindowCancellation` (#767). This module formalizes the crossing statement:
`flintC` is defined exactly as the bench defines it, with the tree's `t0` and `rhoBar`
(the bench's `t0` is the same root, `6.28983598884`), proved continuous on `(0, ∞)`
(`continuousOn_flintC`), and a sign change on an interval gives a crossing radius in it
(`exists_crossing`). The certified sign evaluations at the bracket endpoints are the next
stage of this module.
-/

open MeasureTheory Set Filter Topology GppPacketPairing GppWindowCancellation
  GppArithmeticReflection

namespace GppWindowCrossing

/-- The bump profile `φ(u) = exp(-1/(1 - u^2))` for `|u| < 1`, `0` outside: Flint's raw
bump at radius `1`, written with Mathlib's `expNegInvGlue`. -/
noncomputable def bumpProfile (u : ℝ) : ℝ := expNegInvGlue (1 - u ^ 2)

/-- Flint's raw bump family: `flintBump a x = exp(-1/(1 - (x/a)^2))` for `|x| < a`,
`0` outside, exactly as her bench scripts define it. -/
noncomputable def flintBump (a x : ℝ) : ℝ := bumpProfile (x / a)

/-- The cosine transform `ĥ_a(t) = ∫ h_a(x) cos(tx) dx` of the raw bump. -/
noncomputable def flintHat (a t : ℝ) : ℝ := ∫ x : ℝ, flintBump a x * Real.cos (t * x)

/-- The negative-`ρ̄` part `arch_neg(a) = (1/π) ∫₀^{t₀} ĥ_a(t) ρ̄(t) dt`, with the tree's
cut `t0` and weight `rhoBar`. -/
noncomputable def flintArchNeg (a : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in Icc 0 t0, flintHat a t * rhoBar t

/-- Flint's cancellation function `C(a) = pole(a) + arch_neg(a)`, where
`pole(a) = poleTerm (flintBump a) = 2 ∫ h_a(x) cosh(x/2) dx`. -/
noncomputable def flintC (a : ℝ) : ℝ := poleTerm (flintBump a) + flintArchNeg a

theorem bumpProfile_apply_of_abs_lt {u : ℝ} (hu : |u| < 1) :
    bumpProfile u = Real.exp (-1 / (1 - u ^ 2)) := by
  have h : (0 : ℝ) < 1 - u ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one u).2 hu
    linarith
  unfold bumpProfile expNegInvGlue
  split_ifs with hle
  · exact absurd hle (not_le.2 h)
  · congr 1
    rw [neg_div, one_div]

theorem bumpProfile_eq_zero_of_abs_ge {u : ℝ} (hu : 1 ≤ |u|) : bumpProfile u = 0 := by
  have h : (1 : ℝ) - u ^ 2 ≤ 0 := by
    have := (one_le_sq_iff_one_le_abs u).2 hu
    linarith
  exact expNegInvGlue.zero_of_nonpos h

theorem bumpProfile_nonneg (u : ℝ) : 0 ≤ bumpProfile u := expNegInvGlue.nonneg _

theorem bumpProfile_le (u : ℝ) : bumpProfile u ≤ Real.exp (-1) := by
  have h1 : bumpProfile u ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by nlinarith [sq_nonneg u])
  have h2 : expNegInvGlue (1 : ℝ) = Real.exp (-1) := by
    unfold expNegInvGlue
    split_ifs with hle
    · norm_num at hle
    · norm_num
  rwa [h2] at h1

theorem bumpProfile_even (u : ℝ) : bumpProfile (-u) = bumpProfile u := by
  unfold bumpProfile
  rw [neg_sq]

theorem continuous_bumpProfile : Continuous bumpProfile :=
  (expNegInvGlue.contDiff (n := 1)).continuous.comp
    (continuous_const.sub (continuous_id.pow 2))

theorem flintBump_nonneg (a x : ℝ) : 0 ≤ flintBump a x := bumpProfile_nonneg _

theorem flintBump_le (a x : ℝ) : flintBump a x ≤ Real.exp (-1) := bumpProfile_le _

theorem flintBump_eq_zero_of_abs_ge {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    flintBump a x = 0 := by
  apply bumpProfile_eq_zero_of_abs_ge
  rw [abs_div, abs_of_pos ha]
  exact (one_le_div ha).2 hx

theorem continuous_flintBump (a : ℝ) : Continuous (flintBump a) :=
  continuous_bumpProfile.comp (continuous_id.div_const a)

theorem integrable_flintBump_mul {a : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun x => flintBump a x * w x) := by
  have hsupp : ∀ x ∉ Icc (-a) a, flintBump a x * w x = 0 := by
    intro x hx
    have hxabs : a < |x| := by
      by_contra h
      exact hx ⟨by linarith [neg_abs_le x, not_lt.1 h], by linarith [le_abs_self x, not_lt.1 h]⟩
    rw [flintBump_eq_zero_of_abs_ge ha hxabs.le, zero_mul]
  have hind : (Icc (-a) a).indicator (fun x => flintBump a x * w x)
      = fun x => flintBump a x * w x := by
    funext x
    by_cases hx : x ∈ Icc (-a) a
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsupp x hx]
  rw [← hind, integrable_indicator_iff measurableSet_Icc]
  exact ((continuous_flintBump a).mul hw).integrableOn_Icc

/-- Continuity in the radius of a bump integral against a fixed continuous weight, by
dominated convergence: near `a₀ > 0` the bumps live in `[-2a₀, 2a₀]` and are bounded by
`exp(-1)`. -/
theorem continuousAt_integral_flintBump_mul {a₀ : ℝ} (ha₀ : 0 < a₀) {w : ℝ → ℝ}
    (hw : Continuous w) :
    ContinuousAt (fun a => ∫ x : ℝ, flintBump a x * w x) a₀ := by
  set B : ℝ → ℝ := (Icc (-(2 * a₀)) (2 * a₀)).indicator
    (fun x => Real.exp (-1) * |w x|) with hB
  have hB_int : Integrable B := by
    rw [hB, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul hw.abs).integrableOn_Icc
  show Tendsto (fun a => ∫ x : ℝ, flintBump a x * w x) (𝓝 a₀)
    (𝓝 (∫ x : ℝ, flintBump a₀ x * w x))
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [eventually_gt_nhds ha₀] with a ha
    exact ((continuous_flintBump a).mul hw).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : a₀ / 2 < a₀) (by linarith : a₀ < 2 * a₀)]
      with a ha
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Icc (-(2 * a₀)) (2 * a₀)
    · rw [hB, indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (flintBump_nonneg a x)]
      exact mul_le_mul_of_nonneg_right (flintBump_le a x) (abs_nonneg _)
    · have hxabs : 2 * a₀ < |x| := by
        by_contra h
        exact hx ⟨by linarith [neg_abs_le x, not_lt.1 h],
          by linarith [le_abs_self x, not_lt.1 h]⟩
      have hzero : flintBump a x = 0 :=
        flintBump_eq_zero_of_abs_ge (by linarith [ha.1]) (by linarith [ha.2, hxabs.le])
      rw [hB, indicator_of_notMem hx, hzero, zero_mul, norm_zero]
  · refine Filter.Eventually.of_forall fun x => ?_
    have hcont : ContinuousAt (fun a => flintBump a x) a₀ :=
      continuous_bumpProfile.continuousAt.comp
        (continuousAt_const.div continuousAt_id ha₀.ne')
    exact hcont.mul continuousAt_const

theorem continuousAt_poleTerm_flintBump {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousAt (fun a => poleTerm (flintBump a)) a₀ := by
  have hw : Continuous (fun x : ℝ => 2 * Real.cosh (x / 2)) :=
    continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))
  show ContinuousAt (fun a => ∫ x : ℝ, flintBump a x * (2 * Real.cosh (x / 2))) a₀
  exact continuousAt_integral_flintBump_mul ha₀ hw

theorem continuous_flintHat {a : ℝ} (ha : 0 < a) : Continuous (flintHat a) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  show Tendsto (fun t => ∫ x : ℝ, flintBump a x * Real.cos (t * x)) (𝓝 t₀)
    (𝓝 (∫ x : ℝ, flintBump a x * Real.cos (t₀ * x)))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => flintBump a x) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact ((continuous_flintBump a).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (flintBump_nonneg a x)]
    have hcos : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [mul_nonneg (flintBump_nonneg a x) (sub_nonneg.mpr hcos)]
  · have h := integrable_flintBump_mul ha (w := fun _ => (1 : ℝ)) continuous_const
    simpa using h
  · refine Filter.Eventually.of_forall fun x => ?_
    exact continuousAt_const.mul
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt)

theorem abs_flintHat_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |flintHat a t| ≤ ∫ x : ℝ, flintBump a x := by
  unfold flintHat
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine integral_mono_ae ?_ ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hcont : Continuous (fun x => ‖flintBump a x * Real.cos (t * x)‖) :=
      ((continuous_flintBump a).mul (by fun_prop)).norm
    have hsupp : ∀ x ∉ Icc (-a) a, ‖flintBump a x * Real.cos (t * x)‖ = 0 := by
      intro x hx
      have hxabs : a < |x| := by
        by_contra h
        exact hx ⟨by linarith [neg_abs_le x, not_lt.1 h],
          by linarith [le_abs_self x, not_lt.1 h]⟩
      rw [flintBump_eq_zero_of_abs_ge ha hxabs.le, zero_mul, norm_zero]
    have hind : (Icc (-a) a).indicator (fun x => ‖flintBump a x * Real.cos (t * x)‖)
        = fun x => ‖flintBump a x * Real.cos (t * x)‖ := by
      funext x
      by_cases hx : x ∈ Icc (-a) a
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupp x hx]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    exact hcont.integrableOn_Icc
  · have h := integrable_flintBump_mul ha (w := fun _ => (1 : ℝ)) continuous_const
    simpa using h
  · show ‖flintBump a x * Real.cos (t * x)‖ ≤ flintBump a x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (flintBump_nonneg a x)]
    have hcos : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [mul_nonneg (flintBump_nonneg a x) (sub_nonneg.mpr hcos)]

theorem continuousAt_flintArchNeg {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousAt flintArchNeg a₀ := by
  have hM : ContinuousAt (fun a => ∫ x : ℝ, flintBump a x) a₀ := by
    have h := continuousAt_integral_flintBump_mul ha₀ (w := fun _ => (1 : ℝ)) continuous_const
    simpa using h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ a in 𝓝 a₀, ∫ x : ℝ, flintBump a x ≤ C := by
    refine ⟨(∫ x : ℝ, flintBump a₀ x) + 1, ?_⟩
    have hev : ∀ᶠ a in 𝓝 a₀, (∫ x : ℝ, flintBump a x) < (∫ x : ℝ, flintBump a₀ x) + 1 :=
      hM.eventually_lt continuousAt_const
        (by show (∫ x : ℝ, flintBump a₀ x) < (∫ x : ℝ, flintBump a₀ x) + 1; linarith)
    filter_upwards [hev] with a ha
    exact ha.le
  unfold flintArchNeg
  refine ContinuousAt.mul continuousAt_const ?_
  show Tendsto (fun a => ∫ t in Icc 0 t0, flintHat a t * rhoBar t) (𝓝 a₀)
    (𝓝 (∫ t in Icc 0 t0, flintHat a₀ t * rhoBar t))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => |C| * |rhoBar t|) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_nhds ha₀] with a ha
    exact ((continuous_flintHat ha).mul continuous_rhoBar).aestronglyMeasurable
  · filter_upwards [hC, eventually_gt_nhds ha₀] with a haC ha
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |flintHat a t| ≤ |C| :=
      le_trans (abs_flintHat_le ha t) (le_trans haC (le_abs_self C))
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · exact (continuous_const.mul continuous_rhoBar.abs).integrableOn_Icc
  · refine Filter.Eventually.of_forall fun t => ?_
    have hhat : ContinuousAt (fun a => flintHat a t) a₀ := by
      show ContinuousAt (fun a => ∫ x : ℝ, flintBump a x * Real.cos (t * x)) a₀
      exact continuousAt_integral_flintBump_mul ha₀
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hhat.mul continuousAt_const

theorem continuousAt_flintC {a₀ : ℝ} (ha₀ : 0 < a₀) : ContinuousAt flintC a₀ :=
  (continuousAt_poleTerm_flintBump ha₀).add (continuousAt_flintArchNeg ha₀)

theorem continuousOn_flintC : ContinuousOn flintC (Ioi 0) :=
  fun _a ha => (continuousAt_flintC ha).continuousWithinAt

/-- **A sign change of `C` on an interval gives a crossing radius in it.** With the
certified sign evaluations at the bracket endpoints, this is Flint's crossing
`a* ∈ [0.6175, 0.61875]` as a theorem. -/
theorem exists_crossing {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂)
    (hneg : flintC a₁ < 0) (hpos : 0 < flintC a₂) :
    ∃ a ∈ Ioo a₁ a₂, flintC a = 0 := by
  have hcont : ContinuousOn flintC (Icc a₁ a₂) :=
    continuousOn_flintC.mono (fun x hx => lt_of_lt_of_le h₁ hx.1)
  have hmem : (0 : ℝ) ∈ Ioo (flintC a₁) (flintC a₂) := ⟨hneg, hpos⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo h₁₂.le hcont hmem
  exact ⟨a, ha, hfa⟩

end GppWindowCrossing

#print axioms GppWindowCrossing.continuousOn_flintC
#print axioms GppWindowCrossing.exists_crossing
