/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PairingDensityMoment

/-!
# Density with both moments killed, part A: the fourth-order annihilation

Let `D` be a measurable weight of polynomial growth. The explicit-formula class kills the pole term
`2 f̂(1) f̂(0)` of `autocorr f` by `f̂(1) = 0` and `f̂(0) = 0`, where
`f̂(1) = ∫ f e^{u/2}` and `f̂(0) = ∫ f e^{−u/2}`. This module proves

* `fourth_order_annihilation`: if `∫ D ‖f̂‖² = 0` for every real test function `f` supported in
  `[−L/2, L/2]` with `f̂(1) = 0` and `f̂(0) = 0`, then `∫ D (t² + ¼)² Re ψ̂ = 0` for every real test
  function `ψ` supported in `[−L'', L'']`, `L'' < L`.

Here `(t² + ¼)² ψ̂` is the transform of `(∂² − ¼)² ψ`; the next modules turn this into the annihilation
of `Re φ̂` for every `φ` on the window with `∫ φ cosh(x/2) = 0 = ∫ φ x sinh(x/2)`.

## Proof

For `0 < δ`, `ε` and a centre `a` put
`g_{δ,a} = ρ_ε(· − a − δ) + ρ_ε(· − a + δ) − 2 cosh(δ/2) ρ_ε(· − a)`.
Translation multiplies `∫ ρ e^{c u}` by `e^{c·shift}`, so for `c = ±½` the moment of `g_{δ,a}` is
`e^{ca} ρ̃(c) (e^{cδ} + e^{−cδ} − 2 cosh(δ/2)) = 0` (`spectralTransform_combo2_zero`), and
`ĝ_{δ,a}(t) = θ_δ(t) e^{ita} ρ̂_ε(t)` with `θ_δ(t) = 2 cos(tδ) − 2 cosh(δ/2)` (`hline_combo2`).
The hypothesis on `g_{δ,0}` and on `g_{δ,x/2} − g_{δ,−x/2}` gives
`∫ D ‖ρ̂_ε‖² θ_δ² cos(tx) dt = 0` for `|x|/2 + δ + ε ≤ L/2`. Fubini against `ψ` and division by `δ⁴`
(`|θ_δ| ≤ δ²(1 + t²)` and `θ_δ/δ² → −(t² + ¼)`) give the result as `ε = δ → 0`.

The weight `D` takes exactly two hypotheses: measurability and polynomial growth; the conclusion is
the weak form `∫ D (t² + ¼)² Re ψ̂ = 0`.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppArithmeticReflection GppExplicitFormulaE1 GppAutocorrTransport
  GppPairingDensity GppPairingDensityMoment

namespace GppPairingDensityTwo

/-- `θ_δ(t) = 2 cos(tδ) − 2 cosh(δ/2)`. -/
noncomputable def theta (δ t : ℝ) : ℝ := 2 * Real.cos (t * δ) - 2 * Real.cosh (δ / 2)

/-- The second-difference test function `ρ(· − a − δ) + ρ(· − a + δ) − 2 cosh(δ/2) ρ(· − a)`. -/
noncomputable def combo2 (ε : ℝ) (hε : 0 < ε) (δ a : ℝ) : ℝ → ℝ :=
  rhoT ε hε (a + δ) + rhoT ε hε (a - δ) + fun u => (-(2 * Real.cosh (δ / 2))) * rhoT ε hε a u

theorem isTestFunction_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsTestFunction f) :
    IsTestFunction (fun u => c * f u) := ⟨contDiff_const.mul hf.1, hf.2.mul_left⟩

theorem isTestFunction_combo2 (ε : ℝ) (hε : 0 < ε) (δ a : ℝ) : IsTestFunction (combo2 ε hε δ a) :=
  isTestFunction_add (isTestFunction_add (isTestFunction_rhoT ε hε (a + δ))
    (isTestFunction_rhoT ε hε (a - δ))) (isTestFunction_const_mul _ (isTestFunction_rhoT ε hε a))

theorem combo2_window {ε : ℝ} (hε : 0 < ε) {L δ a : ℝ} (h : |a| + |δ| + ε ≤ L / 2) {y : ℝ}
    (hy : L / 2 < |y|) : combo2 ε hε δ a y = 0 := by
  have h1 : |y| - |a + δ| ≤ |y - (a + δ)| := abs_sub_abs_le_abs_sub y (a + δ)
  have h2 : |y| - |a - δ| ≤ |y - (a - δ)| := abs_sub_abs_le_abs_sub y (a - δ)
  have h3 : |y| - |a| ≤ |y - a| := abs_sub_abs_le_abs_sub y a
  have e1 : |a + δ| ≤ |a| + |δ| := abs_add_le a δ
  have e2 : |a - δ| ≤ |a| + |δ| := abs_sub a δ
  have z1 : rhoT ε hε (a + δ) y = 0 := rhoT_eq_zero ε hε _ (by linarith [abs_nonneg δ])
  have z2 : rhoT ε hε (a - δ) y = 0 := rhoT_eq_zero ε hε _ (by linarith [abs_nonneg δ])
  have z3 : rhoT ε hε a y = 0 := rhoT_eq_zero ε hε _ (by linarith [abs_nonneg δ])
  simp [combo2, z1, z2, z3]

/-! ### Transforms -/

theorem spectralTransform_translate (g : ℝ → ℝ) (a : ℝ) (s : ℂ) :
    spectralTransform (fun u => g (u - a)) s =
      Complex.exp ((s - 1 / 2) * (a : ℂ)) * spectralTransform g s := by
  unfold spectralTransform
  have h : ∀ u : ℝ, ((g (u - a) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
      (fun v : ℝ => Complex.exp ((s - 1 / 2) * (a : ℂ)) * ((g v : ℂ) *
        Complex.exp ((s - 1 / 2) * (v : ℂ)))) (u - a) := by
    intro u
    simp only
    rw [← mul_assoc, mul_comm (Complex.exp _) (g (u - a) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun v : ℝ => Complex.exp ((s - 1 / 2) * (a : ℂ)) *
    ((g v : ℂ) * Complex.exp ((s - 1 / 2) * (v : ℂ)))) a, integral_const_mul]

theorem spectralTransform_add' {f h : ℝ → ℝ} (hf : IsTestFunction f) (hh : IsTestFunction h)
    (s : ℂ) : spectralTransform (f + h) s = spectralTransform f s + spectralTransform h s := by
  unfold spectralTransform
  rw [← integral_add (integrable_spectral hf s) (integrable_spectral hh s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [add_mul]

theorem spectralTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    spectralTransform (fun u => c * f u) s = (c : ℂ) * spectralTransform f s := by
  unfold spectralTransform
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  push_cast
  ring

theorem spectralTransform_combo2 (ε : ℝ) (hε : 0 < ε) (δ a : ℝ) (s : ℂ) :
    spectralTransform (combo2 ε hε δ a) s =
      Complex.exp ((s - 1 / 2) * (a : ℂ)) * spectralTransform (rho ε hε) s *
        (Complex.exp ((s - 1 / 2) * (δ : ℂ)) + Complex.exp (-((s - 1 / 2) * (δ : ℂ))) -
          2 * (Real.cosh (δ / 2) : ℂ)) := by
  have hT := isTestFunction_rhoT ε hε
  unfold combo2
  rw [spectralTransform_add' (isTestFunction_add (hT (a + δ)) (hT (a - δ)))
    (isTestFunction_const_mul _ (hT a)), spectralTransform_add' (hT (a + δ)) (hT (a - δ)),
    spectralTransform_const_mul]
  have hrT : ∀ b : ℝ, rhoT ε hε b = fun u => rho ε hε (u - b) := fun b => rfl
  rw [hrT, hrT, hrT, spectralTransform_translate, spectralTransform_translate,
    spectralTransform_translate]
  have e1 : Complex.exp ((s - 1 / 2) * ((a + δ : ℝ) : ℂ)) =
      Complex.exp ((s - 1 / 2) * (a : ℂ)) * Complex.exp ((s - 1 / 2) * (δ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp ((s - 1 / 2) * ((a - δ : ℝ) : ℂ)) =
      Complex.exp ((s - 1 / 2) * (a : ℂ)) * Complex.exp (-((s - 1 / 2) * (δ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  push_cast
  ring

theorem spectralTransform_combo2_zero (ε : ℝ) (hε : 0 < ε) (δ a : ℝ) {s : ℂ}
    (hs : s = 1 ∨ s = 0) : spectralTransform (combo2 ε hε δ a) s = 0 := by
  rw [spectralTransform_combo2]
  have hc : ((Real.cosh (δ / 2) : ℝ) : ℂ) =
      (Complex.exp ((δ : ℂ) / 2) + Complex.exp (-((δ : ℂ) / 2))) / 2 := by
    rw [Real.cosh_eq]; push_cast; ring
  rcases hs with rfl | rfl
  · have h : ((1 : ℂ) - 1 / 2) * (δ : ℂ) = (δ : ℂ) / 2 := by ring
    rw [h, hc]; ring
  · have h : ((0 : ℂ) - 1 / 2) * (δ : ℂ) = -((δ : ℂ) / 2) := by ring
    rw [h, hc, neg_neg]; ring

/-- `ĝ_{δ,a}(t) = θ_δ(t) e^{ita} ρ̂_ε(t)`. -/
theorem hline_combo2 (ε : ℝ) (hε : 0 < ε) (δ a t : ℝ) :
    hline (combo2 ε hε δ a) t =
      ((theta δ t : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) * hline (rho ε hε) t := by
  unfold hline
  rw [spectralTransform_combo2]
  have h1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 / 2) = (t : ℂ) * Complex.I := by ring
  rw [h1]
  have hcos : Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) +
      Complex.exp (-((t : ℂ) * Complex.I * (δ : ℂ))) = ((2 * Real.cos (t * δ) : ℝ) : ℂ) := by
    have e : (t : ℂ) * Complex.I * (δ : ℂ) = (((t * δ : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have h2 : Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hcos, h2]
  simp only [theta]
  push_cast
  ring

theorem norm_exp_I_mul (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y

theorem norm_hline_combo2 (ε : ℝ) (hε : 0 < ε) (δ a t : ℝ) :
    ‖hline (combo2 ε hε δ a) t‖ = |theta δ t| * ‖hline (rho ε hε) t‖ := by
  rw [hline_combo2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul, mul_one]

/-- The antisymmetrised second difference, supported on the window when `|x|/2 + δ + ε ≤ L/2`. -/
noncomputable def gdiff (ε : ℝ) (hε : 0 < ε) (δ x : ℝ) : ℝ → ℝ :=
  combo2 ε hε δ (x / 2) + fun u => (-1 : ℝ) * combo2 ε hε δ (-(x / 2)) u

theorem isTestFunction_gdiff (ε : ℝ) (hε : 0 < ε) (δ x : ℝ) : IsTestFunction (gdiff ε hε δ x) :=
  isTestFunction_add (isTestFunction_combo2 ε hε δ (x / 2))
    (isTestFunction_const_mul _ (isTestFunction_combo2 ε hε δ (-(x / 2))))

theorem gdiff_window {ε : ℝ} (hε : 0 < ε) {L δ x : ℝ} (h : |x| / 2 + |δ| + ε ≤ L / 2) {y : ℝ}
    (hy : L / 2 < |y|) : gdiff ε hε δ x y = 0 := by
  have hx : |x / 2| = |x| / 2 := by rw [abs_div]; simp
  have hx' : |-(x / 2)| = |x| / 2 := by rw [abs_neg, hx]
  have z1 : combo2 ε hε δ (x / 2) y = 0 := combo2_window hε (by rw [hx]; exact h) hy
  have z2 : combo2 ε hε δ (-(x / 2)) y = 0 := combo2_window hε (by rw [hx']; exact h) hy
  simp [gdiff, z1, z2]

theorem spectralTransform_gdiff_zero (ε : ℝ) (hε : 0 < ε) (δ x : ℝ) {s : ℂ} (hs : s = 1 ∨ s = 0) :
    spectralTransform (gdiff ε hε δ x) s = 0 := by
  unfold gdiff
  rw [spectralTransform_add' (isTestFunction_combo2 ε hε δ (x / 2))
    (isTestFunction_const_mul _ (isTestFunction_combo2 ε hε δ (-(x / 2)))),
    spectralTransform_const_mul, spectralTransform_combo2_zero ε hε δ _ hs,
    spectralTransform_combo2_zero ε hε δ _ hs]
  simp

theorem hline_gdiff (ε : ℝ) (hε : 0 < ε) (δ x t : ℝ) :
    hline (gdiff ε hε δ x) t = ((theta δ t : ℝ) : ℂ) * hline (rho ε hε) t *
      (Complex.exp (Complex.I * ((t * (x / 2) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((t * (-(x / 2)) : ℝ) : ℂ))) := by
  unfold gdiff
  rw [hline_add (isTestFunction_combo2 ε hε δ (x / 2))
    (isTestFunction_const_mul _ (isTestFunction_combo2 ε hε δ (-(x / 2)))), hline_const_mul,
    hline_combo2, hline_combo2]
  push_cast
  ring

theorem norm_sq_exp_sub (y : ℝ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - Complex.exp (Complex.I * ((-y : ℝ) : ℂ))‖ ^ 2 =
      2 - 2 * Real.cos (2 * y) := by
  have h : Complex.exp (Complex.I * (y : ℂ)) - Complex.exp (Complex.I * ((-y : ℝ) : ℂ)) =
      ((2 * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (y : ℂ), mul_comm Complex.I ((-y : ℝ) : ℂ), Complex.exp_mul_I,
      Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.cos_two_mul]
  linear_combination 4 * Real.sin_sq_add_cos_sq y

theorem norm_sq_hline_gdiff (ε : ℝ) (hε : 0 < ε) (δ x t : ℝ) :
    ‖hline (gdiff ε hε δ x) t‖ ^ 2 =
      theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2 * (2 - 2 * Real.cos (t * x)) := by
  rw [hline_gdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hy : t * (-(x / 2)) = -(t * (x / 2)) := by ring
  rw [hy, mul_pow, mul_pow, sq_abs, norm_sq_exp_sub]
  have : 2 * (t * (x / 2)) = t * x := by ring
  rw [this]

theorem norm_sq_hline_combo2 (ε : ℝ) (hε : 0 < ε) (δ a t : ℝ) :
    ‖hline (combo2 ε hε δ a) t‖ ^ 2 = theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2 := by
  rw [norm_hline_combo2, mul_pow, sq_abs]

/-! ### Integrability of the weights -/

theorem integrable_weight_theta {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) (ε : ℝ)
    (hε : 0 < ε) (δ : ℝ) :
    Integrable (fun t : ℝ => D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)) := by
  have hW := integrable_weight hD hb ε hε
  set B : ℝ := 2 + 2 * Real.cosh (δ / 2) with hB
  have hB0 : 0 ≤ B := by have := Real.cosh_pos (δ / 2); rw [hB]; positivity
  refine (hW.norm.const_mul (B ^ 2)).mono' ?_ ?_
  · refine hD.aestronglyMeasurable.mul ?_
    have hc : Continuous fun t : ℝ => theta δ t := by
      unfold theta; fun_prop
    exact ((hc.pow 2).mul ((hline_continuous (isTestFunction_rho ε hε)).norm.pow 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    have hθ : |theta δ t| ≤ B := by
      unfold theta
      have h1 : |Real.cos (t * δ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : 0 ≤ Real.cosh (δ / 2) := (Real.cosh_pos _).le
      rw [abs_le] at h1 ⊢
      constructor <;> nlinarith [Real.one_le_cosh (δ / 2)]
    have hθ2 : theta δ t ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
    have hP : 0 ≤ ‖hline (rho ε hε) t‖ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (theta δ t)), abs_of_nonneg hP]
    calc |D t| * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)
        ≤ |D t| * (B ^ 2 * ‖hline (rho ε hε) t‖ ^ 2) := by gcongr
      _ = B ^ 2 * (|D t| * ‖hline (rho ε hε) t‖ ^ 2) := by ring

theorem integrable_weight_theta_cos {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) (ε : ℝ)
    (hε : 0 < ε) (δ x : ℝ) :
    Integrable (fun t : ℝ => D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2) * Real.cos (t * x)) := by
  refine (integrable_weight_theta hD hb ε hε δ).norm.mono' ?_ ?_
  · have hc : Continuous fun t : ℝ => theta δ t := by
      unfold theta; fun_prop
    exact (hD.aestronglyMeasurable.mul (((hc.pow 2).mul
      ((hline_continuous (isTestFunction_rho ε hε)).norm.pow 2)).aestronglyMeasurable)).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    calc ‖D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)‖ * |Real.cos (t * x)|
        ≤ ‖D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)‖ * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = ‖D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)‖ := mul_one _

/-! ### The cosine transform of `D θ_δ² ‖ρ̂_ε‖²` vanishes on the window -/

theorem cosine_vanishing_two {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L : ℝ}
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → spectralTransform f 0 = 0 →
        ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) {x : ℝ} (hx : |x| / 2 + |δ| + ε ≤ L / 2) :
    ∫ t : ℝ, D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2) * Real.cos (t * x) = 0 := by
  have hx0 : 0 ≤ |x| / 2 := by positivity
  have h0 := H (combo2 ε hε δ 0) (isTestFunction_combo2 ε hε δ 0)
    (fun y hy => combo2_window hε (by simp; linarith) hy)
    (spectralTransform_combo2_zero ε hε δ 0 (Or.inl rfl))
    (spectralTransform_combo2_zero ε hε δ 0 (Or.inr rfl))
  have hG := H (gdiff ε hε δ x) (isTestFunction_gdiff ε hε δ x)
    (fun y hy => gdiff_window hε hx hy)
    (spectralTransform_gdiff_zero ε hε δ x (Or.inl rfl))
    (spectralTransform_gdiff_zero ε hε δ x (Or.inr rfl))
  have hw := integrable_weight_theta hD hb ε hε δ
  have hwc := integrable_weight_theta_cos hD hb ε hε δ x
  simp only [norm_sq_hline_combo2] at h0
  have e : ∫ t : ℝ, D t * ‖hline (gdiff ε hε δ x) t‖ ^ 2 =
      2 * (∫ t : ℝ, D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2)) -
        2 * ∫ t : ℝ, D t * (theta δ t ^ 2 * ‖hline (rho ε hε) t‖ ^ 2) * Real.cos (t * x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hw.const_mul 2) (hwc.const_mul 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_sq_hline_gdiff]
    ring
  rw [e, h0] at hG
  linarith

/-! ### From the cosine transform to the annihilation of `Re ψ̂` -/

theorem integral_weight_re {w : ℝ → ℝ} (hwm : Measurable w) (hwi : Integrable w) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) :
    ∫ t : ℝ, w t * (hline φ t).re = ∫ x : ℝ, φ x * ∫ t : ℝ, w t * Real.cos (t * x) := by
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
  rw [e1, integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  ring

theorem weighted_annihilation_two {w : ℝ → ℝ} (hwm : Measurable w) (hwi : Integrable w) {R : ℝ}
    (hcos : ∀ x : ℝ, |x| ≤ R → ∫ t : ℝ, w t * Real.cos (t * x) = 0) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) (hφs : ∀ x : ℝ, R < |x| → φ x = 0) :
    ∫ t : ℝ, w t * (hline φ t).re = 0 := by
  rw [integral_weight_re hwm hwi hφ]
  have : ∀ x : ℝ, φ x * ∫ t : ℝ, w t * Real.cos (t * x) = 0 := by
    intro x
    by_cases hx : |x| ≤ R
    · rw [hcos x hx, mul_zero]
    · rw [hφs x (not_le.mp hx), zero_mul]
  simp [this]

/-! ### Bounds on `θ_δ` -/

theorem cosh_bound {y : ℝ} (hy : |y| ≤ 1) : |Real.cosh y - 1 - y ^ 2 / 2| ≤ 5 / 96 * y ^ 4 := by
  have h1 := Real.exp_bound (x := y) hy (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -y) (by simpa using hy) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have h4 : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
  rw [h4] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  rw [Real.cosh_eq]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem theta_abs_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    |theta δ t| ≤ δ ^ 2 * (1 + t ^ 2) := by
  have hc1 : Real.cos (t * δ) ≤ 1 := Real.cos_le_one _
  have hc2 : 1 - (t * δ) ^ 2 / 2 ≤ Real.cos (t * δ) := Real.one_sub_sq_div_two_le_cos
  have hh1 : 1 ≤ Real.cosh (δ / 2) := Real.one_le_cosh _
  have hb := cosh_bound (y := δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_le] at hb
  have hy4 : (δ / 2) ^ 4 ≤ (δ / 2) ^ 2 := by
    have h0 : 0 ≤ (δ / 2) ^ 2 := sq_nonneg _
    have h1 : (δ / 2) ^ 2 ≤ 1 := by nlinarith
    calc (δ / 2) ^ 4 = (δ / 2) ^ 2 * (δ / 2) ^ 2 := by ring
      _ ≤ (δ / 2) ^ 2 * 1 := by gcongr
      _ = (δ / 2) ^ 2 := mul_one _
  unfold theta
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg δ, mul_nonneg (sq_nonneg t) (sq_nonneg δ)]

theorem tendsto_theta_div (t : ℝ) {δ : ℕ → ℝ} (hpos : ∀ n, 0 < δ n)
    (h0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => theta (δ n) t / δ n ^ 2) atTop (𝓝 (-(t ^ 2 + 1 / 4))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n in atTop, ‖theta (δ n) t / δ n ^ 2 - -(t ^ 2 + 1 / 4)‖ ≤
      5 / 48 * (t ^ 4 + 1 / 16) * δ n ^ 2 := by
    have hev : ∀ᶠ n in atTop, |t * δ n| ≤ 1 ∧ |δ n / 2| ≤ 1 := by
      have h1 : Tendsto (fun n => t * δ n) atTop (𝓝 0) := by simpa using h0.const_mul t
      have h2 : Tendsto (fun n => δ n / 2) atTop (𝓝 0) := by simpa using h0.div_const 2
      have h1' : Tendsto (fun n => |t * δ n|) atTop (𝓝 0) := by simpa using h1.abs
      have h2' : Tendsto (fun n => |δ n / 2|) atTop (𝓝 0) := by simpa using h2.abs
      have e1 := h1'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
      have e2 := h2'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
      exact (e1.and e2).mono fun n hn => hn
    filter_upwards [hev] with n ⟨h1, h2⟩
    have hd := hpos n
    have c1 := Real.cos_bound h1
    have c2 := cosh_bound h2
    have h4 : |t * δ n| ^ 4 = (t * δ n) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [h4] at c1
    have key : theta (δ n) t / δ n ^ 2 - -(t ^ 2 + 1 / 4) =
        (2 * (Real.cos (t * δ n) - (1 - (t * δ n) ^ 2 / 2)) -
          2 * (Real.cosh (δ n / 2) - 1 - (δ n / 2) ^ 2 / 2)) / δ n ^ 2 := by
      unfold theta
      field_simp
      ring
    rw [key, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < δ n ^ 2),
      div_le_iff₀ (by positivity)]
    calc |2 * (Real.cos (t * δ n) - (1 - (t * δ n) ^ 2 / 2)) -
          2 * (Real.cosh (δ n / 2) - 1 - (δ n / 2) ^ 2 / 2)|
        ≤ |2 * (Real.cos (t * δ n) - (1 - (t * δ n) ^ 2 / 2))| +
          |2 * (Real.cosh (δ n / 2) - 1 - (δ n / 2) ^ 2 / 2)| := abs_sub _ _
      _ = 2 * |Real.cos (t * δ n) - (1 - (t * δ n) ^ 2 / 2)| +
          2 * |Real.cosh (δ n / 2) - 1 - (δ n / 2) ^ 2 / 2| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * ((t * δ n) ^ 4 * (5 / 96)) + 2 * (5 / 96 * (δ n / 2) ^ 4) := by gcongr
      _ = 5 / 48 * (t ^ 4 + 1 / 16) * δ n ^ 2 * δ n ^ 2 := by ring
  have hlim : Tendsto (fun n => 5 / 48 * (t ^ 4 + 1 / 16) * δ n ^ 2) atTop (𝓝 0) := by
    simpa using ((h0.pow 2).const_mul (5 / 48 * (t ^ 4 + 1 / 16)))
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) hb hlim

/-! ### The fourth-order annihilation -/

theorem tendsto_hline_rho_seq {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (h0 : Tendsto ε atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun n => hline (rho (ε n) (hε n)) t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun n => ε n * |t|) atTop (𝓝 0) := by simpa using h0.mul_const |t|
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_hline_rho_sub_one_le _ (hε n) t) h3

/-- **Fourth-order annihilation.** Let `D` be a measurable weight of polynomial growth. If
`∫ D ‖f̂‖² = 0` for every real test function `f` supported in `[−L/2, L/2]` with `f̂(1) = 0` and
`f̂(0) = 0`, then `∫ D (t² + ¼)² Re ψ̂ = 0` for every real test function `ψ` supported in
`[−L'', L'']`, `L'' < L`. -/
theorem fourth_order_annihilation {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L L'' : ℝ}
    (hLL : L'' < L)
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → spectralTransform f 0 = 0 →
        ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    {ψ : ℝ → ℝ} (hψ : IsTestFunction ψ) (hψs : ∀ x : ℝ, L'' < |x| → ψ x = 0) :
    ∫ t : ℝ, D t * ((t ^ 2 + 1 / 4) ^ 2 * (hline ψ t).re) = 0 := by
  set κ : ℝ := min ((L - L'') / 4) (1 / 2) with hκ
  have hκpos : 0 < κ := lt_min (by linarith) (by norm_num)
  have hκle : κ ≤ (L - L'') / 4 := min_le_left _ _
  have hκle2 : κ ≤ 1 / 2 := min_le_right _ _
  set δ : ℕ → ℝ := fun n => κ / ((n : ℝ) + 2) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => div_pos hκpos (by positivity)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat κ).comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun n => ?_
    simp only [Function.comp, hδ]
    push_cast
    rfl
  have hδle : ∀ n, δ n ≤ κ / 2 := fun n => by
    simp only [hδ]
    exact div_le_div_of_nonneg_left hκpos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => by linarith [hδle n]
  have hwin : ∀ n : ℕ, ∀ x : ℝ, |x| ≤ L'' → |x| / 2 + |δ n| + δ n ≤ L / 2 := by
    intro n x hx
    rw [abs_of_pos (hδpos n)]
    have := hδle n
    linarith
  have hmeasθ : ∀ n : ℕ, Measurable fun t : ℝ => D t * (theta (δ n) t ^ 2 *
      ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2) := fun n => by
    have hc : Continuous fun t : ℝ => theta (δ n) t := by unfold theta; fun_prop
    exact hD.mul ((hc.pow 2).mul
      ((hline_continuous (isTestFunction_rho _ (hδpos n))).norm.pow 2)).measurable
  have hzero : ∀ n : ℕ, ∫ t : ℝ, D t * (theta (δ n) t ^ 2 * ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2) *
      (hline ψ t).re = 0 := fun n =>
    weighted_annihilation_two (hmeasθ n) (integrable_weight_theta hD hb _ (hδpos n) (δ n))
      (fun x hx => cosine_vanishing_two hD hb H _ (hδpos n) (δ n) (hwin n x hx)) hψ hψs
  obtain ⟨C, N, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < 1 + |(0 : ℝ)| ^ N := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [abs_nonneg (D 0)]
  have hI := fun k : ℕ => integrable_pow_mul_hline hψ k
  have hbd : Integrable (fun t : ℝ => C * (2 * (|t| ^ 0 * ‖hline ψ t‖ + |t| ^ 4 * ‖hline ψ t‖ +
      (|t| ^ N * ‖hline ψ t‖ + |t| ^ (N + 4) * ‖hline ψ t‖)))) :=
    ((((hI 0).add (hI 4)).add ((hI N).add (hI (N + 4)))).const_mul 2).const_mul C
  have hmeasF : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ =>
      D t * (‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 * (theta (δ n) t / δ n ^ 2) ^ 2) *
        (hline ψ t).re) volume := fun n => by
    have hc : Continuous fun t : ℝ => theta (δ n) t := by unfold theta; fun_prop
    exact (hD.aestronglyMeasurable.mul
      ((((hline_continuous (isTestFunction_rho _ (hδpos n))).norm.pow 2).mul
        ((hc.div_const _).pow 2)).aestronglyMeasurable)).mul
      (Complex.continuous_re.comp (hline_continuous hψ)).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (t : ℝ) => D t * (‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 *
      (theta (δ n) t / δ n ^ 2) ^ 2) * (hline ψ t).re)
    (f := fun t : ℝ => D t * ((t ^ 2 + 1 / 4) ^ 2 * (hline ψ t).re))
    _ hmeasF hbd
    (fun n => Filter.Eventually.of_forall fun t => by
      have hP : ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 ≤ 1 := by
        have := norm_hline_rho_le _ (hδpos n) t
        nlinarith [norm_nonneg (hline (rho (δ n) (hδpos n)) t)]
      have hθ : |theta (δ n) t / δ n ^ 2| ≤ 1 + t ^ 2 := by
        rw [abs_div, abs_of_pos (by have := hδpos n; positivity : 0 < δ n ^ 2),
          div_le_iff₀ (by have := hδpos n; positivity)]
        have := theta_abs_le (hδpos n) (hδ1 n) t
        linarith
      have hθ2 : (theta (δ n) t / δ n ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
      have hq : (1 + t ^ 2) ^ 2 ≤ 2 * (1 + |t| ^ 4) := by
        have : |t| ^ 4 = (t ^ 2) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
        rw [this]; nlinarith [sq_nonneg (t ^ 2 - 1)]
      have hre : |(hline ψ t).re| ≤ ‖hline ψ t‖ := Complex.abs_re_le_norm _
      have hmid : 0 ≤ ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 * (theta (δ n) t / δ n ^ 2) ^ 2 := by
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hmid]
      have hmid2 : ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 * (theta (δ n) t / δ n ^ 2) ^ 2 ≤
          1 * (2 * (1 + |t| ^ 4)) :=
        mul_le_mul hP (hθ2.trans hq) (sq_nonneg _) (by norm_num)
      calc |D t| * (‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 * (theta (δ n) t / δ n ^ 2) ^ 2) *
            |(hline ψ t).re|
          ≤ |D t| * (1 * (2 * (1 + |t| ^ 4))) * ‖hline ψ t‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmid2 (abs_nonneg _)) hre (abs_nonneg _)
              (by positivity)
        _ ≤ (C * (1 + |t| ^ N)) * (2 * (1 + |t| ^ 4)) * ‖hline ψ t‖ := by
            rw [one_mul]
            have h2 : 0 ≤ 2 * (1 + |t| ^ 4) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC t) h2) (norm_nonneg _)
        _ = C * (2 * (|t| ^ 0 * ‖hline ψ t‖ + |t| ^ 4 * ‖hline ψ t‖ +
              (|t| ^ N * ‖hline ψ t‖ + |t| ^ (N + 4) * ‖hline ψ t‖))) := by
            rw [pow_add]; ring)
    (Filter.Eventually.of_forall fun t => by
      have h1 := tendsto_hline_rho_seq hδpos hδ0 t
      have h2 : Tendsto (fun n => ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2) atTop
          (𝓝 (‖(1 : ℂ)‖ ^ 2)) := (h1.norm).pow 2
      simp only [norm_one, one_pow] at h2
      have h3 := tendsto_theta_div t hδpos hδ0
      have h4 := ((h2.mul (h3.pow 2)).const_mul (D t)).mul_const ((hline ψ t).re)
      have h5 : D t * (1 * (-(t ^ 2 + 1 / 4)) ^ 2) * (hline ψ t).re =
          D t * ((t ^ 2 + 1 / 4) ^ 2 * (hline ψ t).re) := by ring
      rw [h5] at h4
      exact h4)
  have hF0 : ∀ n : ℕ, ∫ t : ℝ, D t * (‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 *
      (theta (δ n) t / δ n ^ 2) ^ 2) * (hline ψ t).re = 0 := by
    intro n
    have hd : δ n ≠ 0 := (hδpos n).ne'
    have : ∀ t : ℝ, D t * (‖hline (rho (δ n) (hδpos n)) t‖ ^ 2 *
        (theta (δ n) t / δ n ^ 2) ^ 2) * (hline ψ t).re =
        ((δ n ^ 2) ^ 2)⁻¹ * (D t * (theta (δ n) t ^ 2 * ‖hline (rho (δ n) (hδpos n)) t‖ ^ 2) *
          (hline ψ t).re) := fun t => by
      field_simp
    simp_rw [this]
    rw [integral_const_mul, hzero n, mul_zero]
  simp only [hF0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end GppPairingDensityTwo

#print axioms GppPairingDensityTwo.spectralTransform_combo2_zero
#print axioms GppPairingDensityTwo.cosine_vanishing_two
#print axioms GppPairingDensityTwo.theta_abs_le
#print axioms GppPairingDensityTwo.tendsto_theta_div
#print axioms GppPairingDensityTwo.fourth_order_annihilation
