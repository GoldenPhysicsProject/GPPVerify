/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PairingDensity

/-!
# Density on the window with one moment killed: the annihilator is a multiple of `cosh(x/2)`

`PairingDensity` proves: a polynomially bounded weight `D` that annihilates `‖f̂‖²` on **all** real
test functions `f` supported in `[−L/2, L/2]` annihilates `Re φ̂` on all test functions on `(−L, L)`.
The explicit-formula class is smaller: the pole term of `autocorr f` is `2 f̂(1) f̂(0)`, so killing it
by one condition means `f̂(1) = 0`, where `f̂(1) = ∫ f(u) e^{u/2} du` (`spectralTransform f 1`).

This module proves the one-moment version.

* `density_annihilator_moment`: if `∫ D ‖f̂‖² = 0` for every real test function `f` supported in
  `[−L/2, L/2]` with `f̂(1) = 0`, then `∫ D Re φ̂ = 0` for every real test function `φ` supported in
  `[−L', L']`, `L' < L`, with `∫ φ(x) cosh(x/2) dx = 0`.

So, on the one-moment class, the annihilator of the pairing is at most a multiple of
`φ ↦ ∫ φ(x) cosh(x/2) dx`: one linear functional of codimension one, and no more.

## Proof

The same bump argument as `PairingDensity`, with one change at the cosine step. For `|x| ≤ L − 2ε`
put `g = ρ_ε(· − x/2) − e^{x/2} ρ_ε(· + x/2)`. Translation multiplies `∫ ρ e^{u/2}` by `e^{shift/2}`,
so `ĝ(1) = 0`, and `g` is supported in the window. Then
`‖ĝ(t)‖² = ‖ρ̂_ε(t)‖² (1 + e^x − 2 e^{x/2} cos(tx))`, and `∫ D ‖ĝ‖² = 0` is the identity

`∫ D ‖ρ̂_ε‖² cos(tx) dt = cosh(x/2) ∫ D ‖ρ̂_ε‖² dt`   (`cosine_moment`).

No polarization and no functional equation: one function does it. Fubini against `φ` gives
`∫ D ‖ρ̂_ε‖² Re φ̂ = (∫ D ‖ρ̂_ε‖²) · ∫ φ cosh(x/2) = 0`, and `ε → 0` is the dominated convergence of
`PairingDensity`.

**Scope.** The module is about the one-moment class `f̂(1) = 0`, for a weight `D` that is merely
measurable of polynomial growth; the conclusion is a statement about the pairing `∫ D Re φ̂`. The
class with both `f̂(1) = 0` and `f̂(0) = 0` (the full `PoleKilled` class) has the two annihilator
functionals `cosh(x/2)` and `x sinh(x/2)`; it is the next step.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppArithmeticReflection GppExplicitFormulaE1 GppAutocorrTransport
  GppPairingDensity

namespace GppPairingDensityMoment

/-- The test function `ρ_ε(· − x/2) − e^{x/2} ρ_ε(· + x/2)`. -/
noncomputable def combo (ε : ℝ) (hε : 0 < ε) (x : ℝ) : ℝ → ℝ :=
  rhoT ε hε (x / 2) + fun u => (-Real.exp (x / 2)) * rhoT ε hε (-(x / 2)) u

theorem isTestFunction_combo (ε : ℝ) (hε : 0 < ε) (x : ℝ) : IsTestFunction (combo ε hε x) := by
  refine isTestFunction_add (isTestFunction_rhoT ε hε (x / 2)) ⟨?_, ?_⟩
  · exact contDiff_const.mul (isTestFunction_rhoT ε hε (-(x / 2))).1
  · exact (isTestFunction_rhoT ε hε (-(x / 2))).2.mul_left

theorem combo_window {ε : ℝ} (hε : 0 < ε) {L x : ℝ} (hx : |x| ≤ L - 2 * ε) {y : ℝ}
    (hy : L / 2 < |y|) : combo ε hε x y = 0 := by
  have hax : |x / 2| ≤ |x| / 2 := by rw [abs_div]; simp
  have hbx : |-(x / 2)| ≤ |x| / 2 := by rw [abs_neg]; exact hax
  simp [combo, rhoT_window hε hx hax hy, rhoT_window hε hx hbx hy]

theorem hline_const_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hline (fun u => c * f u) t = (c : ℂ) * hline f t := by
  unfold hline spectralTransform
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  push_cast
  ring

theorem hline_combo (ε : ℝ) (hε : 0 < ε) (x t : ℝ) :
    hline (combo ε hε x) t =
      hline (rhoT ε hε (x / 2)) t - (Real.exp (x / 2) : ℂ) * hline (rhoT ε hε (-(x / 2))) t := by
  unfold combo
  rw [hline_add (isTestFunction_rhoT ε hε (x / 2))
    ⟨contDiff_const.mul (isTestFunction_rhoT ε hε (-(x / 2))).1,
      (isTestFunction_rhoT ε hε (-(x / 2))).2.mul_left⟩, hline_const_mul]
  push_cast
  ring

/-- `‖ĝ(t)‖² = ‖ρ̂_ε(t)‖² (1 + e^x − 2 e^{x/2} cos(tx))`. -/
theorem norm_sq_hline_combo (ε : ℝ) (hε : 0 < ε) (x t : ℝ) :
    ‖hline (combo ε hε x) t‖ ^ 2 =
      ‖hline (rho ε hε) t‖ ^ 2 * (1 + Real.exp x - 2 * Real.exp (x / 2) * Real.cos (t * x)) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  set A := hline (rhoT ε hε (x / 2)) t with hA
  set B := hline (rhoT ε hε (-(x / 2))) t with hB
  set c : ℝ := Real.exp (x / 2) with hc
  rw [hline_combo, hsq]
  have hexp : (A - (c : ℂ) * B) * (starRingEnd ℂ) (A - (c : ℂ) * B) =
      A * (starRingEnd ℂ) A - (c : ℂ) * (A * (starRingEnd ℂ) B) -
        (c : ℂ) * (B * (starRingEnd ℂ) A) + ((c * c : ℝ) : ℂ) * (B * (starRingEnd ℂ) B) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [hexp]
  have e1 : x / 2 - -(x / 2) = x := by ring
  have e2 : -(x / 2) - x / 2 = -x := by ring
  have r1 := re_hline_rhoT_mul_conj ε hε (x / 2) (x / 2) t
  have r2 := re_hline_rhoT_mul_conj ε hε (x / 2) (-(x / 2)) t
  have r3 := re_hline_rhoT_mul_conj ε hε (-(x / 2)) (x / 2) t
  have r4 := re_hline_rhoT_mul_conj ε hε (-(x / 2)) (-(x / 2)) t
  rw [sub_self, mul_zero, Real.cos_zero, mul_one] at r1 r4
  rw [e1] at r2
  rw [e2, mul_neg, Real.cos_neg] at r3
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  rw [r1, r2, r3, r4]
  have hcc : c * c = Real.exp x := by
    rw [hc, ← Real.exp_add]; congr 1; ring
  rw [hcc]
  ring

/-- The first moment of a translate of `ρ_ε`: `ρ̂_ε` at `1` times `e^{a/2}`. -/
theorem spectralTransform_translate_one (g : ℝ → ℝ) (a : ℝ) :
    spectralTransform (fun u => g (u - a)) 1 =
      Complex.exp ((a : ℂ) / 2) * spectralTransform g 1 := by
  unfold spectralTransform
  have h : ∀ u : ℝ, ((g (u - a) : ℝ) : ℂ) * Complex.exp (((1 : ℂ) - 1 / 2) * (u : ℂ)) =
      (fun v : ℝ => Complex.exp ((a : ℂ) / 2) * ((g v : ℂ) *
        Complex.exp (((1 : ℂ) - 1 / 2) * (v : ℂ)))) (u - a) := by
    intro u
    simp only
    rw [← mul_assoc, mul_comm (Complex.exp _) (g (u - a) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun v : ℝ => Complex.exp ((a : ℂ) / 2) *
    ((g v : ℂ) * Complex.exp (((1 : ℂ) - 1 / 2) * (v : ℂ)))) a, integral_const_mul]

theorem spectralTransform_combo_one (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    spectralTransform (combo ε hε x) 1 = 0 := by
  have hT := isTestFunction_rhoT ε hε
  have hb : IsTestFunction (fun u => (-Real.exp (x / 2)) * rhoT ε hε (-(x / 2)) u) :=
    ⟨contDiff_const.mul (hT (-(x / 2))).1, (hT (-(x / 2))).2.mul_left⟩
  have hadd : spectralTransform (combo ε hε x) 1 =
      spectralTransform (rhoT ε hε (x / 2)) 1 +
        spectralTransform (fun u => (-Real.exp (x / 2)) * rhoT ε hε (-(x / 2)) u) 1 := by
    unfold combo spectralTransform
    rw [← integral_add (integrable_spectral (hT (x / 2)) _) (integrable_spectral hb _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [add_mul]
  have hmul : spectralTransform (fun u => (-Real.exp (x / 2)) * rhoT ε hε (-(x / 2)) u) 1 =
      ((-Real.exp (x / 2) : ℝ) : ℂ) * spectralTransform (rhoT ε hε (-(x / 2))) 1 := by
    unfold spectralTransform
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    push_cast
    ring
  have ha := spectralTransform_translate_one (rho ε hε) (x / 2)
  have hb' := spectralTransform_translate_one (rho ε hε) (-(x / 2))
  change spectralTransform (fun u => rho ε hε (u - x / 2)) 1 = _ at ha
  change spectralTransform (fun u => rho ε hε (u - -(x / 2))) 1 = _ at hb'
  have hrT : ∀ a : ℝ, rhoT ε hε a = fun u => rho ε hε (u - a) := fun a => rfl
  rw [hadd, hmul, hrT, hrT, ha, hb']
  have h1 : Complex.exp (((x / 2 : ℝ) : ℂ) / 2) = Complex.exp ((x : ℂ) / 4) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (((-(x / 2) : ℝ) : ℂ) / 2) = Complex.exp (-((x : ℂ) / 4)) := by
    congr 1; push_cast; ring
  have h3 : ((-Real.exp (x / 2) : ℝ) : ℂ) = -Complex.exp ((x : ℂ) / 2) := by
    push_cast
    rfl
  have h4 : Complex.exp ((x : ℂ) / 2) * Complex.exp (-((x : ℂ) / 4)) = Complex.exp ((x : ℂ) / 4) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  linear_combination (spectralTransform (rho ε hε) 1) * (-1 : ℂ) * h4

theorem integrable_weight_cos {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) (ε : ℝ)
    (hε : 0 < ε) (x : ℝ) :
    Integrable (fun t : ℝ => D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x))) := by
  refine (integrable_weight hD hb ε hε).norm.mono' ?_ ?_
  · exact hD.aestronglyMeasurable.mul
      ((((hline_continuous (isTestFunction_rho ε hε)).norm.pow 2).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖hline (rho ε hε) t‖ ^ 2)]
    have h1 : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
    calc |D t| * (‖hline (rho ε hε) t‖ ^ 2 * |Real.cos (t * x)|)
        ≤ |D t| * (‖hline (rho ε hε) t‖ ^ 2 * 1) := by gcongr
      _ = |D t| * ‖hline (rho ε hε) t‖ ^ 2 := by rw [mul_one]

/-- **The cosine transform on the one-moment class.** For `|x| ≤ L − 2ε`,
`∫ D ‖ρ̂_ε‖² cos(tx) = cosh(x/2) ∫ D ‖ρ̂_ε‖²`. -/
theorem cosine_moment {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L : ℝ}
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ L - 2 * ε) :
    ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x)) =
      Real.cosh (x / 2) * ∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2 := by
  have h0 := H (combo ε hε x) (isTestFunction_combo ε hε x)
    (fun y hy => combo_window hε hx hy) (spectralTransform_combo_one ε hε x)
  have hW := integrable_weight hD hb ε hε
  have hK := integrable_weight_cos hD hb ε hε x
  have e : ∫ t : ℝ, D t * ‖hline (combo ε hε x) t‖ ^ 2 =
      (1 + Real.exp x) * (∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2) -
        (2 * Real.exp (x / 2)) * ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x)) := by
    have hs := integral_sub (hW.const_mul (1 + Real.exp x)) (hK.const_mul (2 * Real.exp (x / 2)))
    rw [integral_const_mul, integral_const_mul] at hs
    rw [← hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_sq_hline_combo]
    ring
  rw [e] at h0
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hcosh : 2 * Real.exp (x / 2) * Real.cosh (x / 2) = 1 + Real.exp x := by
    rw [Real.cosh_eq]
    linear_combination h1 + h2
  have hpos : (2 * Real.exp (x / 2)) ≠ 0 := by positivity
  refine mul_left_cancel₀ hpos ?_
  linear_combination (-1 : ℝ) * h0 - (∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2) * hcosh

/-- **Weighted annihilation, one moment.** For `φ` supported in `|x| ≤ L − 2ε`,
`∫ D ‖ρ̂_ε‖² Re φ̂ = (∫ D ‖ρ̂_ε‖²) · ∫ φ(x) cosh(x/2) dx`. -/
theorem weighted_annihilation_moment {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L : ℝ}
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    (hφs : ∀ x : ℝ, L - 2 * ε < |x| → φ x = 0) :
    ∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2 * (hline φ t).re =
      (∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2) * ∫ x : ℝ, φ x * Real.cosh (x / 2) := by
  set w : ℝ → ℝ := fun t => D t * ‖hline (rho ε hε) t‖ ^ 2 with hw
  have hwi : Integrable w := integrable_weight hD hb ε hε
  have hwm : Measurable w :=
    hD.mul ((hline_continuous (isTestFunction_rho ε hε)).norm.pow 2).measurable
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hF : Integrable (fun p : ℝ × ℝ => w p.1 * (φ p.2 * Real.cos (p.1 * p.2)))
      (volume.prod volume) := by
    refine (hwi.norm.mul_prod hφi.norm).mono' ?_ ?_
    · exact (hwm.comp measurable_fst).aestronglyMeasurable.mul
        (((hφ.1.continuous.measurable.comp measurable_snd).mul
          (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd))).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [norm_mul, Real.norm_eq_abs]
      have : |Real.cos (p.1 * p.2)| ≤ 1 := Real.abs_cos_le_one _
      calc |w p.1| * (|φ p.2| * |Real.cos (p.1 * p.2)|) ≤ |w p.1| * (|φ p.2| * 1) := by gcongr
        _ = ‖w p.1‖ * ‖φ p.2‖ := by simp
  have e1 : ∫ t : ℝ, w t * (hline φ t).re = ∫ t : ℝ, ∫ x : ℝ, w t * (φ x * Real.cos (t * x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [re_hline_eq hφ t, ← integral_const_mul]
  have e2 : ∫ t : ℝ, ∫ x : ℝ, w t * (φ x * Real.cos (t * x)) =
      ∫ x : ℝ, ∫ t : ℝ, w t * (φ x * Real.cos (t * x)) := integral_integral_swap hF
  have e3 : ∀ x : ℝ, ∫ t : ℝ, w t * (φ x * Real.cos (t * x)) =
      φ x * Real.cosh (x / 2) * ∫ t : ℝ, w t := by
    intro x
    by_cases hx : |x| ≤ L - 2 * ε
    · have hk := cosine_moment hD hb H ε hε hx
      have : ∫ t : ℝ, w t * (φ x * Real.cos (t * x)) =
          φ x * ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [hw]
        ring
      rw [this, hk]
      simp only [hw]
      ring
    · have hz : φ x = 0 := hφs x (not_le.mp hx)
      simp [hz]
  simp only [hw] at e1 e2 e3 ⊢
  rw [e1, e2]
  simp only [e3]
  rw [integral_mul_const, mul_comm]

/-! ### The one-moment density theorem (weak form) -/

/-- **Density with one moment killed, weak form.** Let `D` be a measurable weight of polynomial
growth. If `∫ D ‖f̂‖² = 0` for every real test function `f` supported in `[−L/2, L/2]` with
`f̂(1) = 0`, then `∫ D Re φ̂ = 0` for every real test function `φ` supported in `[−L', L']`,
`L' < L`, with `∫ φ(x) cosh(x/2) dx = 0`. -/
theorem density_annihilator_moment {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L L' : ℝ}
    (hLL : L' < L)
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (hφs : ∀ x : ℝ, L' < |x| → φ x = 0)
    (hφm : ∫ x : ℝ, φ x * Real.cosh (x / 2) = 0) :
    ∫ t : ℝ, D t * (hline φ t).re = 0 := by
  set c : ℝ := L - L' with hc
  have hcpos : 0 < c := by linarith
  have heps : ∀ n : ℕ, 0 < c / (2 * ((n : ℝ) + 2)) := fun n => by positivity
  have hzero : ∀ n : ℕ, ∫ t : ℝ, D t * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 *
      (hline φ t).re = 0 := by
    intro n
    rw [weighted_annihilation_moment hD hb H _ (heps n) hφ fun x hx => hφs x ?_, hφm, mul_zero]
    have h1 : 2 * (c / (2 * ((n : ℝ) + 2))) ≤ c := by
      rw [show 2 * (c / (2 * ((n : ℝ) + 2))) = c / ((n : ℝ) + 2) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith
  obtain ⟨C, N, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < 1 + |(0 : ℝ)| ^ N := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [abs_nonneg (D 0)]
  have hbd : Integrable (fun t : ℝ => C * (|t| ^ 0 * ‖hline φ t‖ + |t| ^ N * ‖hline φ t‖)) :=
    ((integrable_pow_mul_hline hφ 0).add (integrable_pow_mul_hline hφ N)).const_mul C
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ =>
      D t * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 * (hline φ t).re) volume :=
    fun n =>
    (hD.aestronglyMeasurable.mul
      (((hline_continuous (isTestFunction_rho _ (heps n))).norm.pow 2).aestronglyMeasurable)).mul
      (Complex.continuous_re.comp (hline_continuous hφ)).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (t : ℝ) => D t * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 *
      (hline φ t).re)
    (f := fun t : ℝ => D t * (hline φ t).re)
    _ hmeas hbd
    (fun n => Filter.Eventually.of_forall fun t => by
      have h1 : ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 ≤ 1 := by
        have := norm_hline_rho_le _ (heps n) t
        nlinarith [norm_nonneg (hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t)]
      have h2 : |(hline φ t).re| ≤ ‖hline φ t‖ := Complex.abs_re_le_norm _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2)]
      calc |D t| * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 * |(hline φ t).re|
          ≤ |D t| * 1 * ‖hline φ t‖ := by gcongr
        _ ≤ (C * (1 + |t| ^ N)) * ‖hline φ t‖ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
        _ = C * (|t| ^ 0 * ‖hline φ t‖ + |t| ^ N * ‖hline φ t‖) := by ring)
    (Filter.Eventually.of_forall fun t => by
      have h1 := tendsto_hline_rho_one t (c := c) heps
      have h2 : Tendsto (fun n : ℕ => ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2)
          atTop (𝓝 (‖(1 : ℂ)‖ ^ 2)) := (h1.norm).pow 2
      simp only [norm_one, one_pow] at h2
      have h3 := (h2.const_mul (D t)).mul_const ((hline φ t).re)
      simp only [mul_one] at h3
      simpa [mul_assoc] using h3)
  simp only [hzero] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm.symm

end GppPairingDensityMoment

#print axioms GppPairingDensityMoment.norm_sq_hline_combo
#print axioms GppPairingDensityMoment.spectralTransform_combo_one
#print axioms GppPairingDensityMoment.cosine_moment
#print axioms GppPairingDensityMoment.weighted_annihilation_moment
#print axioms GppPairingDensityMoment.density_annihilator_moment
