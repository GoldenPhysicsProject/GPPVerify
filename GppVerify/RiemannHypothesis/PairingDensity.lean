/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ArchimedeanFrequencySplit
import GppVerify.RiemannHypothesis.AutocorrTransport
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Density on the window: the weak form, with a short proof

Let `D : ℝ → ℝ` be a measurable weight of polynomial growth, and `L > 0`. This module proves

* `density_annihilator`: if `∫ D ‖f̂‖² = 0` for **every** real test function `f` supported in
  `[−L/2, L/2]`, then `∫ D Re φ̂ = 0` for every real test function `φ` supported in `[−L', L']` with
  `L' < L`. Here `f̂ = hline f`, the critical-line transform `f̂(r) = ∫ f(u) e^{iru} du`.

The pairing `∫ D ‖f̂‖²` is the pairing of `D` with `ĝ`, `g = autocorr f`, and `autocorr f` runs over
the autocorrelations supported in `[−L, L]`. So the theorem says: a weight that annihilates all
autocorrelations on the window annihilates every test function on the window, which is the density
of the span of the autocorrelations in the test functions on `(−L, L)`, in the weak form the
explicit-formula arguments use.

## Proof

1. `pair D f h = ∫ D Re(f̂ conj ĥ)` is bilinear and symmetric (`pair_add_left`, `pair_comm`); the
   hypothesis on `f`, `h` and `f + h` gives `pair D f h = 0` (`pair_eq_zero_of_polarization`).
2. For the bump `ρ_ε` (smooth, nonnegative, `∫ ρ_ε = 1`, supported in `(−ε, ε)`) and the translates
   `ρ_ε(· − a)`, `ρ_ε(· − b)`, `hline` of a translate is a phase times `ρ̂_ε`
   (`hline_translate`), so `pair D ρ_{ε,a} ρ_{ε,b} = ∫ D ‖ρ̂_ε‖² cos(t(a − b)) dt` (`pair_rhoT`).
3. With `a = x/2`, `b = −x/2` both translates sit in the window when `|x| ≤ L − 2ε`:
   `∫ D ‖ρ̂_ε‖² cos(tx) dt = 0` there (`cosine_vanishing`).
4. Fubini against a test function `φ` supported in `|x| ≤ L − 2ε` gives
   `∫ D ‖ρ̂_ε‖² Re φ̂ = 0` (`weighted_annihilation`).
5. `‖ρ̂_ε(t) − 1‖ ≤ ε|t|` (`norm_hline_rho_sub_one_le`) and `‖ρ̂_ε‖ ≤ 1`: dominated convergence as
   `ε → 0` (`density_annihilator`).

No `autocorr` density in the `C^∞` topology and no tensor-product approximation is needed.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppArithmeticReflection GppExplicitFormulaE1 GppAutocorrTransport
open scoped FourierTransform

namespace GppPairingDensity

/-- `hline f` is bounded by the `L¹` norm of `f`. -/
theorem norm_hline_le {f : ℝ → ℝ} (t : ℝ) :
    ‖hline f t‖ ≤ ∫ u : ℝ, |f u| := by
  unfold hline spectralTransform
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 / 2) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Polynomial weights against `hline f` stay integrable (Schwartz decay of the transform). -/
theorem integrable_pow_mul_hline {f : ℝ → ℝ} (hf : IsTestFunction f) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * ‖hline f t‖) := by
  have h : hline f = fun r => (𝓕 (shiftedSchwartz hf (1 / 2))) (-r / (2 * Real.pi)) :=
    funext (hline_eq_fourier hf)
  rw [h]
  have hI := (𝓕 (shiftedSchwartz hf (1 / 2))).integrable_pow_mul volume k
  have := hI.comp_mul_left' (R := -(2 * Real.pi)⁻¹) (by simp [Real.pi_ne_zero])
  refine (this.const_mul ((2 * Real.pi) ^ k)).congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Real.norm_eq_abs]
  have e : (-(2 * Real.pi)⁻¹ * r) = -r / (2 * Real.pi) := by field_simp
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_pow]
  field_simp

/-! ### A bump of width `ε` and its translates -/

/-- The bump of radius `ε` (inner radius `ε/2`). -/
noncomputable def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

/-- The normalised bump `ρ_ε`: smooth, nonnegative, `∫ ρ_ε = 1`, supported in `(−ε, ε)`. -/
noncomputable def rho (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ := (bump ε hε).normed volume

theorem rho_nonneg (ε : ℝ) (hε : 0 < ε) (u : ℝ) : 0 ≤ rho ε hε u :=
  (bump ε hε).nonneg_normed u

theorem integral_rho (ε : ℝ) (hε : 0 < ε) : ∫ u : ℝ, rho ε hε u = 1 :=
  (bump ε hε).integral_normed

theorem rho_eq_zero (ε : ℝ) (hε : 0 < ε) {u : ℝ} (hu : ε ≤ |u|) : rho ε hε u = 0 := by
  by_contra h
  have : u ∈ Function.support (rho ε hε) := h
  rw [rho, ContDiffBump.support_normed_eq] at this
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
  have hr : (bump ε hε).rOut = ε := rfl
  rw [hr] at this
  linarith

theorem isTestFunction_rho (ε : ℝ) (hε : 0 < ε) : IsTestFunction (rho ε hε) :=
  ⟨(bump ε hε).contDiff_normed, (bump ε hε).hasCompactSupport_normed⟩

theorem integrable_rho (ε : ℝ) (hε : 0 < ε) : Integrable (rho ε hε) :=
  ((bump ε hε).contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
    (bump ε hε).hasCompactSupport_normed

/-- The translate `ρ_ε(· − a)`. -/
noncomputable def rhoT (ε : ℝ) (hε : 0 < ε) (a : ℝ) (u : ℝ) : ℝ := rho ε hε (u - a)

theorem isTestFunction_rhoT (ε : ℝ) (hε : 0 < ε) (a : ℝ) : IsTestFunction (rhoT ε hε a) := by
  refine ⟨(bump ε hε).contDiff_normed.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact (bump ε hε).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight a)

theorem rhoT_eq_zero (ε : ℝ) (hε : 0 < ε) (a : ℝ) {u : ℝ} (hu : ε ≤ |u - a|) :
    rhoT ε hε a u = 0 := rho_eq_zero ε hε hu

/-- Translation multiplies the critical-line transform by a phase. -/
theorem hline_translate (g : ℝ → ℝ) (a r : ℝ) :
    hline (fun u => g (u - a)) r = Complex.exp (Complex.I * ((r * a : ℝ) : ℂ)) * hline g r := by
  unfold hline spectralTransform
  have h : ∀ u : ℝ, ((g (u - a) : ℝ) : ℂ) *
      Complex.exp (((1 / 2 : ℂ) + (r : ℂ) * Complex.I - 1 / 2) * (u : ℂ)) =
      (fun v : ℝ => Complex.exp (Complex.I * ((r * a : ℝ) : ℂ)) * ((g v : ℂ) *
        Complex.exp (((1 / 2 : ℂ) + (r : ℂ) * Complex.I - 1 / 2) * (v : ℂ)))) (u - a) := by
    intro u
    simp only
    rw [← mul_assoc, mul_comm (Complex.exp _) (g (u - a) : ℂ), mul_assoc, ← Complex.exp_add]
    · congr 2
      push_cast
      ring
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun v : ℝ => Complex.exp (Complex.I * ((r * a : ℝ) : ℂ)) *
    ((g v : ℂ) * Complex.exp (((1 / 2 : ℂ) + (r : ℂ) * Complex.I - 1 / 2) * (v : ℂ)))) a,
    integral_const_mul]

/-! ### The transform of `ρ_ε` -/

theorem norm_hline_rho_le (ε : ℝ) (hε : 0 < ε) (t : ℝ) : ‖hline (rho ε hε) t‖ ≤ 1 := by
  refine (norm_hline_le t).trans (le_of_eq ?_)
  have : ∀ u, |rho ε hε u| = rho ε hε u := fun u => abs_of_nonneg (rho_nonneg ε hε u)
  simp_rw [this]
  exact integral_rho ε hε

theorem hline_rho_eq (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    hline (rho ε hε) t = ∫ u : ℝ, ((rho ε hε u : ℝ) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
  unfold hline spectralTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 2
  push_cast
  ring

/-- `‖ρ̂_ε(t) − 1‖ ≤ ε |t|`: the transform of the bump tends to `1`. -/
theorem norm_hline_rho_sub_one_le (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖hline (rho ε hε) t - 1‖ ≤ ε * |t| := by
  have h1 : (1 : ℂ) = ∫ u : ℝ, ((rho ε hε u : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_rho]; simp
  have hint : ∀ c : ℂ, Integrable (fun u : ℝ => ((rho ε hε u : ℝ) : ℂ) * c) := fun c =>
    (integrable_rho ε hε).ofReal.mul_const c
  have hI2 : Integrable (fun u : ℝ => ((rho ε hε u : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)) volume := by
    refine (integrable_rho ε hε).mono' ?_ ?_
    · exact ((integrable_rho ε hε).ofReal.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp ((by fun_prop : Continuous fun u : ℝ => ((t * u : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (rho_nonneg ε hε u)]
  have hρ : Integrable (fun u : ℝ => ((rho ε hε u : ℝ) : ℂ)) := (integrable_rho ε hε).ofReal
  have e : (∫ u : ℝ, ((rho ε hε u : ℝ) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)) -
      ∫ u : ℝ, ((rho ε hε u : ℝ) : ℂ) =
      ∫ u : ℝ, (((rho ε hε u : ℝ) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) -
        ((rho ε hε u : ℝ) : ℂ)) := (integral_sub hI2 hρ).symm
  rw [hline_rho_eq, h1, e]
  refine (norm_integral_le_of_norm_le ((integrable_rho ε hε).mul_const (ε * |t|)) ?_).trans
    (le_of_eq (by rw [integral_mul_const, integral_rho, one_mul]))
  refine Filter.Eventually.of_forall fun u => ?_
  by_cases hu : ε ≤ |u|
  · simp [rho_eq_zero ε hε hu]
  · rw [not_le] at hu
    have hexp : ‖Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |t * u| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * u)
      simpa [mul_comm] using this
    calc ‖((rho ε hε u : ℝ) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - ((rho ε hε u : ℝ) : ℂ)‖
        = rho ε hε u * ‖Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1‖ := by
          rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg ε hε u)]
      _ ≤ rho ε hε u * (ε * |t|) := by
          refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (rho_nonneg ε hε u)
          rw [abs_mul]
          nlinarith [abs_nonneg t, abs_nonneg u]

/-! ### The pairing against a weight `D` -/

/-- A polynomial bound on the weight `D`. -/
def PolyBdd (D : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ N : ℕ, ∀ t : ℝ, |D t| ≤ C * (1 + |t| ^ N)

/-- The pairing of two real functions against `D`: `∫ D(t) Re(ĥ_f(t) conj ĥ_h(t)) dt`. -/
noncomputable def pair (D f h : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, D t * (hline f t * (starRingEnd ℂ) (hline h t)).re

theorem hline_add {f h : ℝ → ℝ} (hf : IsTestFunction f) (hh : IsTestFunction h) (t : ℝ) :
    hline (f + h) t = hline f t + hline h t := by
  unfold hline spectralTransform
  rw [← integral_add (integrable_spectral hf _) (integrable_spectral hh _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [add_mul]

theorem isTestFunction_add {f h : ℝ → ℝ} (hf : IsTestFunction f) (hh : IsTestFunction h) :
    IsTestFunction (f + h) := ⟨hf.1.add hh.1, hf.2.add hh.2⟩

theorem integrable_pair {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {f h : ℝ → ℝ}
    (hf : IsTestFunction f) (hh : IsTestFunction h) :
    Integrable (fun t : ℝ => D t * (hline f t * (starRingEnd ℂ) (hline h t)).re) := by
  obtain ⟨C, N, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < 1 + |(0 : ℝ)| ^ N := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [abs_nonneg (D 0)]
  set M : ℝ := ∫ u : ℝ, |h u| with hM
  have hdom : Integrable (fun t : ℝ => C * M * (|t| ^ 0 * ‖hline f t‖ + |t| ^ N * ‖hline f t‖)) :=
    ((integrable_pow_mul_hline hf 0).add (integrable_pow_mul_hline hf N)).const_mul (C * M)
  refine hdom.mono' ?_ ?_
  · refine (hD.aestronglyMeasurable).mul ?_
    exact (Complex.continuous_re.comp
      ((hline_continuous hf).mul (Complex.continuous_conj.comp (hline_continuous hh)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    have h1 : |(hline f t * (starRingEnd ℂ) (hline h t)).re| ≤ ‖hline f t‖ * M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (norm_hline_le t) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |D t| * |(hline f t * (starRingEnd ℂ) (hline h t)).re|
        ≤ (C * (1 + |t| ^ N)) * (‖hline f t‖ * M) :=
          mul_le_mul (hC t) h1 (abs_nonneg _) (by positivity)
      _ = C * M * (|t| ^ 0 * ‖hline f t‖ + |t| ^ N * ‖hline f t‖) := by ring

theorem pair_add_left {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {f h k : ℝ → ℝ}
    (hf : IsTestFunction f) (hh : IsTestFunction h) (hk : IsTestFunction k) :
    pair D (f + h) k = pair D f k + pair D h k := by
  unfold pair
  rw [← integral_add (integrable_pair hD hb hf hk) (integrable_pair hD hb hh hk)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hline_add hf hh, add_mul, Complex.add_re, mul_add]

theorem pair_add_right {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {f h k : ℝ → ℝ}
    (hf : IsTestFunction f) (hh : IsTestFunction h) (hk : IsTestFunction k) :
    pair D k (f + h) = pair D k f + pair D k h := by
  unfold pair
  rw [← integral_add (integrable_pair hD hb hk hf) (integrable_pair hD hb hk hh)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [hline_add hf hh, map_add, mul_add, Complex.add_re]

theorem pair_comm (D f h : ℝ → ℝ) : pair D f h = pair D h f := by
  unfold pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  congr 1
  rw [show hline h t * (starRingEnd ℂ) (hline f t) =
    (starRingEnd ℂ) (hline f t * (starRingEnd ℂ) (hline h t)) by simp [mul_comm]]
  exact (Complex.conj_re _).symm

theorem pair_self (D f : ℝ → ℝ) : pair D f f = ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 := by
  unfold pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **Polarization.** If `∫ D ‖f̂‖²` vanishes on `f`, `h` and `f + h`, then `pair D f h = 0`. -/
theorem pair_eq_zero_of_polarization {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D)
    {f h : ℝ → ℝ} (hf : IsTestFunction f) (hh : IsTestFunction h)
    (h1 : ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0) (h2 : ∫ t : ℝ, D t * ‖hline h t‖ ^ 2 = 0)
    (h3 : ∫ t : ℝ, D t * ‖hline (f + h) t‖ ^ 2 = 0) : pair D f h = 0 := by
  rw [← pair_self] at h1 h2 h3
  rw [pair_add_left hD hb hf hh (isTestFunction_add hf hh), pair_add_right hD hb hf hh hf,
    pair_add_right hD hb hf hh hh, h1, h2, pair_comm D h f] at h3
  linarith

/-! ### The cosine transform of `D ‖ρ̂_ε‖²` vanishes on the window -/

theorem re_hline_rhoT_mul_conj (ε : ℝ) (hε : 0 < ε) (a b t : ℝ) :
    (hline (rhoT ε hε a) t * (starRingEnd ℂ) (hline (rhoT ε hε b) t)).re =
      ‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * (a - b)) := by
  have hz : hline (rhoT ε hε a) t =
      Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) * hline (rho ε hε) t :=
    hline_translate (rho ε hε) a t
  have hw : hline (rhoT ε hε b) t =
      Complex.exp (Complex.I * ((t * b : ℝ) : ℂ)) * hline (rho ε hε) t :=
    hline_translate (rho ε hε) b t
  rw [hz, hw, map_mul, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) (Complex.I * ((t * b : ℝ) : ℂ)) = -(Complex.I * ((t * b : ℝ) : ℂ)) := by
    simp [Complex.conj_ofReal]
  rw [hc]
  have hprod : Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) * hline (rho ε hε) t *
      (Complex.exp (-(Complex.I * ((t * b : ℝ) : ℂ))) * (starRingEnd ℂ) (hline (rho ε hε) t)) =
      (((‖hline (rho ε hε) t‖ ^ 2 : ℝ)) : ℂ) * Complex.exp (((t * (a - b) : ℝ) : ℂ) * Complex.I) := by
    have h1 : hline (rho ε hε) t * (starRingEnd ℂ) (hline (rho ε hε) t) =
        ((‖hline (rho ε hε) t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ((t * b : ℝ) : ℂ))) =
        Complex.exp (((t * (a - b) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc _ = (Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((t * b : ℝ) : ℂ)))) *
          (hline (rho ε hε) t * (starRingEnd ℂ) (hline (rho ε hε) t)) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem pair_rhoT {D : ℝ → ℝ} (ε : ℝ) (hε : 0 < ε) (a b : ℝ) :
    pair D (rhoT ε hε a) (rhoT ε hε b) =
      ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * (a - b))) := by
  unfold pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [re_hline_rhoT_mul_conj]

theorem rhoT_window {ε : ℝ} (hε : 0 < ε) {L x : ℝ} (hx : |x| ≤ L - 2 * ε) {a : ℝ}
    (ha : |a| ≤ |x| / 2) {y : ℝ} (hy : L / 2 < |y|) : rhoT ε hε a y = 0 := by
  refine rhoT_eq_zero ε hε a ?_
  have h1 : |y| - |a| ≤ |y - a| := abs_sub_abs_le_abs_sub y a
  linarith

/-- **The cosine transform of `D ‖ρ̂_ε‖²` vanishes on `|x| ≤ L − 2ε`.** From the hypothesis on the
window class applied to two translates of `ρ_ε` and their sum (polarization). -/
theorem cosine_vanishing {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L : ℝ}
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ L - 2 * ε) :
    ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x)) = 0 := by
  have hax : |x / 2| ≤ |x| / 2 := by rw [abs_div]; simp
  have hbx : |-(x / 2)| ≤ |x| / 2 := by rw [abs_neg]; exact hax
  have hwa : ∀ y : ℝ, L / 2 < |y| → rhoT ε hε (x / 2) y = 0 := fun y hy => rhoT_window hε hx hax hy
  have hwb : ∀ y : ℝ, L / 2 < |y| → rhoT ε hε (-(x / 2)) y = 0 := fun y hy => rhoT_window hε hx hbx hy
  have hwab : ∀ y : ℝ, L / 2 < |y| →
      (rhoT ε hε (x / 2) + rhoT ε hε (-(x / 2))) y = 0 := fun y hy => by
    simp [hwa y hy, hwb y hy]
  have hpair := pair_eq_zero_of_polarization hD hb (isTestFunction_rhoT ε hε (x / 2))
    (isTestFunction_rhoT ε hε (-(x / 2)))
    (H _ (isTestFunction_rhoT ε hε (x / 2)) hwa)
    (H _ (isTestFunction_rhoT ε hε (-(x / 2))) hwb)
    (H _ (isTestFunction_add (isTestFunction_rhoT ε hε (x / 2))
      (isTestFunction_rhoT ε hε (-(x / 2)))) hwab)
  rw [pair_rhoT] at hpair
  have : x / 2 - -(x / 2) = x := by ring
  rwa [this] at hpair

/-! ### From the cosine transform to the annihilation of `Re φ̂` -/

theorem re_hline_eq {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (t : ℝ) :
    (hline φ t).re = ∫ x : ℝ, φ x * Real.cos (t * x) := by
  unfold hline spectralTransform
  have h := integral_re (integrable_spectral hφ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have : ((1 / 2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I - 1 / 2) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  dsimp only
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem integrable_weight {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun t : ℝ => D t * ‖hline (rho ε hε) t‖ ^ 2) := by
  have hρ := isTestFunction_rho ε hε
  obtain ⟨C, N, hC⟩ := hb
  have hdom : Integrable (fun t : ℝ => C * (|t| ^ 0 * ‖hline (rho ε hε) t‖ +
      |t| ^ N * ‖hline (rho ε hε) t‖)) :=
    ((integrable_pow_mul_hline hρ 0).add (integrable_pow_mul_hline hρ N)).const_mul C
  refine hdom.mono' (hD.aestronglyMeasurable.mul
    (((hline_continuous hρ).norm.pow 2).aestronglyMeasurable)) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have h1 : ‖hline (rho ε hε) t‖ ^ 2 ≤ ‖hline (rho ε hε) t‖ := by
    have := norm_hline_rho_le ε hε t
    nlinarith [norm_nonneg (hline (rho ε hε) t)]
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < 1 + |(0 : ℝ)| ^ N := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [abs_nonneg (D 0)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖hline (rho ε hε) t‖ ^ 2)]
  calc |D t| * ‖hline (rho ε hε) t‖ ^ 2 ≤ (C * (1 + |t| ^ N)) * ‖hline (rho ε hε) t‖ :=
        mul_le_mul (hC t) h1 (by positivity) (by positivity)
    _ = C * (|t| ^ 0 * ‖hline (rho ε hε) t‖ + |t| ^ N * ‖hline (rho ε hε) t‖) := by ring

/-- **Weighted annihilation.** For `|x| ≤ L − 2ε` on the support of `φ`,
`∫ D ‖ρ̂_ε‖² Re φ̂ = 0`. -/
theorem weighted_annihilation {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L : ℝ}
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    (hφs : ∀ x : ℝ, L - 2 * ε < |x| → φ x = 0) :
    ∫ t : ℝ, D t * ‖hline (rho ε hε) t‖ ^ 2 * (hline φ t).re = 0 := by
  set w : ℝ → ℝ := fun t => D t * ‖hline (rho ε hε) t‖ ^ 2 with hw
  have hwi : Integrable w := integrable_weight hD hb ε hε
  have hwm : Measurable w := hD.mul ((hline_continuous (isTestFunction_rho ε hε)).norm.pow 2).measurable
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
  have e3 : ∀ x : ℝ, ∫ t : ℝ, w t * (φ x * Real.cos (t * x)) = 0 := by
    intro x
    by_cases hx : |x| ≤ L - 2 * ε
    · have hk := cosine_vanishing hD hb H ε hε hx
      have : ∫ t : ℝ, w t * (φ x * Real.cos (t * x)) = φ x * ∫ t : ℝ, D t * (‖hline (rho ε hε) t‖ ^ 2 * Real.cos (t * x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [hw]
        ring
      rw [this, hk, mul_zero]
    · have hz : φ x = 0 := hφs x (not_le.mp hx)
      simp [hz]
  simp only [hw] at e1 e2 e3 ⊢
  rw [e1, e2]
  simp [e3]

/-! ### The density theorem (weak form) on the window class -/

theorem tendsto_hline_rho_one (t : ℝ) {c : ℝ}
    (heps : ∀ n : ℕ, 0 < c / (2 * ((n : ℝ) + 2))) :
    Tendsto (fun n : ℕ => hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => c / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := (h1.const_mul (c / 2))
    simp only [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    push_cast
    field_simp
    ring
  have h3 : Tendsto (fun n : ℕ => (c / (2 * ((n : ℝ) + 2))) * |t|) atTop (𝓝 0) := by
    simpa using h0.mul_const |t|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_hline_rho_sub_one_le _ (heps n) t) h3

/-- **Density, weak form (full window class).** Let `D` be a measurable weight of polynomial growth.
If `∫ D ‖f̂‖² = 0` for every real test function `f` supported in `[−L/2, L/2]`, then
`∫ D Re φ̂ = 0` for every real test function `φ` supported in `[−L', L']` with `L' < L`: the pairing
of `D` with the transforms of all test functions on the open interval `(−L, L)` vanishes. -/
theorem density_annihilator {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D) {L L' : ℝ}
    (hLL : L' < L)
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (hφs : ∀ x : ℝ, L' < |x| → φ x = 0) :
    ∫ t : ℝ, D t * (hline φ t).re = 0 := by
  set c : ℝ := L - L' with hc
  have hcpos : 0 < c := by linarith
  have heps : ∀ n : ℕ, 0 < c / (2 * ((n : ℝ) + 2)) := fun n => by positivity
  have hzero : ∀ n : ℕ, ∫ t : ℝ, D t * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 *
      (hline φ t).re = 0 := by
    intro n
    refine weighted_annihilation hD hb H _ (heps n) hφ fun x hx => hφs x ?_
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
      D t * ‖hline (rho (c / (2 * ((n : ℝ) + 2))) (heps n)) t‖ ^ 2 * (hline φ t).re) volume := fun n =>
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

end GppPairingDensity

#print axioms GppPairingDensity.pair_eq_zero_of_polarization
#print axioms GppPairingDensity.cosine_vanishing
#print axioms GppPairingDensity.weighted_annihilation
#print axioms GppPairingDensity.density_annihilator
