/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.WindowCancellation
import GppVerify.RiemannHypothesis.KineticSymbolUpper
import GppVerify.RiemannHypothesis.PairingDensity

/-!
# `ρ̄` against a rescaled test function grows like `λ⁻¹ log(1/λ)`

Let `ρ̄(r) = Re ψ(¼ + ir/2) − log π`. For a real test function `f` with `∫ f² > 0` and
`E(u) = ‖f̂(½ + iu)‖² ≥ 0`, this module proves a lower bound for the pairing of `ρ̄` with the
rescaled weight `E(λ t)`, as `λ → 0⁺`:

* `rhoBar_blowup`: there are `δ, m > 0` and `K` with, for `0 < λ ≤ min 1 δ`,
  `λ⁻¹ (m log(δ/λ) − K) ≤ ∫ ρ̄(t) E(λ t) dt`.

The ingredients are the two-sided logarithmic bounds on `ρ̄` already in the tree
(`kineticSymbol_lower`, `kineticSymbol_upper`), the substitution `u = λ t`, and
`∫ E = 2π ∫ f² > 0` (Fourier inversion for the autocorrelation), which makes
`∫_{|u| ≥ δ} E ≥ π ∫ f²` once `δ` is small. Only the lower bound of `ρ̄` is used: `E ≥ 0`.

The constant `m` is `π ∫ f²`. A constant weight pairs with `E(λ t)` to give `2π C f(0)`-type
terms of size `λ⁻¹`, so against `ρ̄` the logarithm wins (`EcorrNoConstantWeight`).
-/

open MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppPacketPairing GppWindowCancellation GppPairingDensity
  GppAutocorrTransport GppArithmeticReflection

namespace GppEcorrScaling

/-! ### Logarithmic bounds on `ρ̄` -/

/-- `ρ̄ ≥ log(1 + |t|) − K₀`. -/
theorem rhoBar_lower : ∃ K₀ : ℝ, ∀ t : ℝ, Real.log (1 + |t|) - K₀ ≤ rhoBar t := by
  set A : ℝ := 40 / 9 - 2 * Real.log 2 - Real.eulerMascheroniConstant - Real.pi / 2 with hA
  refine ⟨Real.log 2 + |A| + |rhoBar 0|, fun t => ?_⟩
  have hev : rhoBar t = GppKinetic.kineticSymbol |t| + rhoBar 0 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact rhoBar_eq_kinetic t
    · rw [h, ← rhoBar_neg t]; exact rhoBar_eq_kinetic (-t)
  rw [hev]
  have hnn := GppKinetic.kineticSymbol_nonneg (abs_nonneg t)
  have h0 : -|rhoBar 0| ≤ rhoBar 0 := neg_abs_le _
  have hA' : -|A| ≤ -A := by linarith [le_abs_self A]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases h1 : 1 ≤ |t|
  · have hpos : 0 < |t| := by linarith
    have hlow := GppKinetic.kineticSymbol_lower hpos
    have hle : Real.log (1 + |t|) ≤ Real.log 2 + Real.log |t| := by
      rw [← Real.log_mul (by norm_num) hpos.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith [abs_nonneg A, abs_nonneg (rhoBar 0)]
  · have h1' : |t| < 1 := not_le.mp h1
    have hle : Real.log (1 + |t|) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [abs_nonneg A, abs_nonneg (rhoBar 0)]

/-- `|ρ̄(t)| ≤ K₁ + |t|`. -/
theorem rhoBar_abs_le : ∃ K₁ : ℝ, ∀ t : ℝ, |rhoBar t| ≤ K₁ + |t| := by
  refine ⟨|rhoBar 0| + (8 + Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2),
    fun t => ?_⟩
  have hev : rhoBar t = GppKinetic.kineticSymbol |t| + rhoBar 0 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact rhoBar_eq_kinetic t
    · rw [h, ← rhoBar_neg t]; exact rhoBar_eq_kinetic (-t)
  have hnn := GppKinetic.kineticSymbol_nonneg (abs_nonneg t)
  have hup := GppKinetic.kineticSymbol_upper |t|
  rw [abs_abs] at hup
  have hlog : Real.log (1 + |t|) ≤ |t| := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |t|)
    linarith
  have hγ : 0 < Real.eulerMascheroniConstant := by
    have := Real.one_half_lt_eulerMascheroniConstant; linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpi := Real.pi_pos
  rw [hev, abs_le]
  constructor <;> linarith [abs_nonneg (rhoBar 0), neg_abs_le (rhoBar 0), le_abs_self (rhoBar 0)]

/-! ### Integrability against `E(u) = ‖f̂(u)‖²` -/

theorem integrable_mul_E {f : ℝ → ℝ} (hf : IsTestFunction f) {P : ℝ → ℝ} (hP : Continuous P)
    {a b : ℝ} (hb : ∀ u, |P u| ≤ a + b * |u|) :
    Integrable (fun u : ℝ => P u * ‖hline f u‖ ^ 2) := by
  set M : ℝ := ∫ u : ℝ, |f u| with hM
  have hM0 : 0 ≤ M := integral_nonneg fun u => abs_nonneg _
  have hE : Integrable (fun u : ℝ => ‖hline f u‖ ^ 2) := integrable_sq hf
  have hu : Integrable (fun u : ℝ => |u| * ‖hline f u‖ ^ 2) := by
    refine (((integrable_pow_mul_hline hf 1).const_mul M)).mono' ?_ ?_
    · exact (continuous_abs.mul ((hline_continuous hf).norm.pow 2)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u => ?_
      have h1 : ‖hline f u‖ ≤ M := norm_hline_le u
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |u| * ‖hline f u‖ ^ 2 = |u| * ‖hline f u‖ * ‖hline f u‖ := by ring
        _ ≤ |u| * ‖hline f u‖ * M := by gcongr
        _ = M * (|u| ^ 1 * ‖hline f u‖) := by ring
  refine ((hE.const_mul a).add (hu.const_mul b)).mono' ?_ ?_
  · exact (hP.mul ((hline_continuous hf).norm.pow 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖hline f u‖ ^ 2)]
    calc |P u| * ‖hline f u‖ ^ 2 ≤ (a + b * |u|) * ‖hline f u‖ ^ 2 := by gcongr; exact hb u
      _ = a * ‖hline f u‖ ^ 2 + b * (|u| * ‖hline f u‖ ^ 2) := by ring

/-- `∫ ‖f̂‖² = 2π ∫ f²`. -/
theorem integral_E {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ∫ u : ℝ, ‖hline f u‖ ^ 2 = 2 * Real.pi * ∫ u : ℝ, f u ^ 2 := by
  have h := integral_hline (isTestFunction_autocorr hf)
  have e : ∀ r : ℝ, hline (autocorr f) r = ((‖hline f r‖ ^ 2 : ℝ) : ℂ) := hline_autocorr hf
  simp only [e] at h
  rw [integral_complex_ofReal, autocorr_zero] at h
  have h' := congrArg Complex.re h
  simpa using h'

/-- The mass of `E` away from the origin: for small `δ`, `∫_{|u| ≥ δ} E ≥ π ∫ f²`. -/
theorem mass_away {f : ℝ → ℝ} (hf : IsTestFunction f) (hQ : 0 < ∫ u : ℝ, f u ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧
      Real.pi * ∫ u : ℝ, f u ^ 2 ≤ ∫ u in {u : ℝ | δ ≤ |u|}, ‖hline f u‖ ^ 2 := by
  set Q : ℝ := ∫ u : ℝ, f u ^ 2 with hQdef
  set M : ℝ := ∫ u : ℝ, |f u| with hM
  have hM0 : 0 ≤ M := integral_nonneg fun u => abs_nonneg _
  have hE : Integrable (fun u : ℝ => ‖hline f u‖ ^ 2) := integrable_sq hf
  have hEle : ∀ u, ‖hline f u‖ ^ 2 ≤ M ^ 2 := fun u =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_hline_le u) 2
  set δ : ℝ := Real.pi * Q / (2 * M ^ 2 + 1) with hδ
  have hδpos : 0 < δ := by positivity
  refine ⟨δ, hδpos, ?_⟩
  set S : Set ℝ := {u : ℝ | δ ≤ |u|} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hsplit := integral_add_compl hSm hE
  have hsub : Sᶜ ⊆ Ioo (-δ) δ := by
    intro u hu
    have : |u| < δ := not_le.mp hu
    exact abs_lt.mp this |> fun h => ⟨h.1, h.2⟩
  have hmono : ∫ u in Sᶜ, ‖hline f u‖ ^ 2 ≤ ∫ u in Ioo (-δ) δ, ‖hline f u‖ ^ 2 :=
    setIntegral_mono_set hE.integrableOn (Filter.Eventually.of_forall fun u => by positivity)
      (Filter.Eventually.of_forall hsub)
  have hbound : ∫ u in Ioo (-δ) δ, ‖hline f u‖ ^ 2 ≤ M ^ 2 * (2 * δ) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (-δ) δ)
      (f := fun u : ℝ => ‖hline f u‖ ^ 2) (C := M ^ 2) (by simp) (fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hEle u)
    have hvol : volume.real (Ioo (-δ) δ) = 2 * δ := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hvol] at this
    exact (le_abs_self _).trans (by simpa using this)
  have hE2 := integral_E hf
  have hδM : 2 * δ * M ^ 2 ≤ Real.pi * Q := by
    have : 2 * δ * M ^ 2 = Real.pi * Q * (2 * M ^ 2 / (2 * M ^ 2 + 1)) := by
      rw [hδ]; field_simp
    rw [this]
    have h1 : 2 * M ^ 2 / (2 * M ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ Real.pi * Q := by positivity
    nlinarith
  linarith

/-- **`ρ̄` against `E(λ t)` blows up like `λ⁻¹ log(1/λ)`.** -/
theorem rhoBar_blowup {f : ℝ → ℝ} (hf : IsTestFunction f) (hQ : 0 < ∫ u : ℝ, f u ^ 2) :
    ∃ δ m K : ℝ, 0 < δ ∧ 0 < m ∧ ∀ lam : ℝ, 0 < lam → lam ≤ min 1 δ →
      lam⁻¹ * (m * Real.log (δ / lam) - K) ≤ ∫ t : ℝ, rhoBar t * ‖hline f (lam * t)‖ ^ 2 := by
  obtain ⟨δ, hδ, hmass⟩ := mass_away hf hQ
  obtain ⟨K₀, hK₀⟩ := rhoBar_lower
  obtain ⟨K₁, hK₁⟩ := rhoBar_abs_le
  set Q : ℝ := ∫ u : ℝ, f u ^ 2 with hQdef
  refine ⟨δ, Real.pi * Q, 2 * Real.pi * Q * K₀, hδ, by positivity, fun lam hlam hle => ?_⟩
  have hlδ : lam ≤ δ := hle.trans (min_le_right _ _)
  have hE : Integrable (fun u : ℝ => ‖hline f u‖ ^ 2) := integrable_sq hf
  have hEnn : ∀ u, 0 ≤ ‖hline f u‖ ^ 2 := fun u => by positivity
  have hli : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hq : ∀ u : ℝ, 0 ≤ |u| / lam := fun u => by positivity
  -- substitution u = lam * t
  have hsub : ∫ t : ℝ, rhoBar t * ‖hline f (lam * t)‖ ^ 2 =
      lam⁻¹ * ∫ u : ℝ, rhoBar (u / lam) * ‖hline f u‖ ^ 2 := by
    have := Measure.integral_comp_mul_left (fun u : ℝ => rhoBar (u / lam) * ‖hline f u‖ ^ 2)
      lam
    rw [abs_of_pos hli, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_div_cancel_left₀ _ hlam.ne']
  rw [hsub]
  refine mul_le_mul_of_nonneg_left ?_ hli.le
  -- integrability
  have hlogint : Integrable (fun u : ℝ => Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2) := by
    have hc : Continuous fun u : ℝ => Real.log (1 + |u| / lam) :=
      Continuous.log (by fun_prop) (fun u => (by linarith [hq u] : (0 : ℝ) < 1 + |u| / lam).ne')
    refine integrable_mul_E hf (P := fun u => Real.log (1 + |u| / lam)) hc
      (a := 0) (b := lam⁻¹) fun u => ?_
    have h0 : 0 ≤ Real.log (1 + |u| / lam) := Real.log_nonneg (by linarith [hq u])
    rw [abs_of_nonneg h0]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |u| / lam)
    have e : lam⁻¹ * |u| = |u| / lam := by field_simp
    linarith
  have hrint : Integrable (fun u : ℝ => rhoBar (u / lam) * ‖hline f u‖ ^ 2) := by
    refine integrable_mul_E hf (P := fun u => rhoBar (u / lam))
      (continuous_rhoBar.comp (continuous_id.div_const lam)) (a := K₁) (b := lam⁻¹) fun u => ?_
    have := hK₁ (u / lam)
    have e : |u / lam| = lam⁻¹ * |u| := by rw [abs_div, abs_of_pos hlam]; field_simp
    linarith
  -- pointwise lower bound
  have hpt : ∀ u : ℝ, (Real.log (1 + |u| / lam) - K₀) * ‖hline f u‖ ^ 2 ≤
      rhoBar (u / lam) * ‖hline f u‖ ^ 2 := fun u => by
    have := hK₀ (u / lam)
    have e : |u / lam| = |u| / lam := by rw [abs_div, abs_of_pos hlam]
    rw [e] at this
    exact mul_le_mul_of_nonneg_right this (hEnn u)
  have hint1 : Integrable (fun u : ℝ => (Real.log (1 + |u| / lam) - K₀) * ‖hline f u‖ ^ 2) := by
    have := hlogint.sub (hE.const_mul K₀)
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.sub_apply]; ring
  have hlow : ∫ u : ℝ, (Real.log (1 + |u| / lam) - K₀) * ‖hline f u‖ ^ 2 ≤
      ∫ u : ℝ, rhoBar (u / lam) * ‖hline f u‖ ^ 2 := integral_mono hint1 hrint hpt
  have hsplit : ∫ u : ℝ, (Real.log (1 + |u| / lam) - K₀) * ‖hline f u‖ ^ 2 =
      (∫ u : ℝ, Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2) - K₀ * ∫ u : ℝ, ‖hline f u‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_sub hlogint (hE.const_mul K₀)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only; ring
  -- the mass away from the origin
  set S : Set ℝ := {u : ℝ | δ ≤ |u|} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hnn : ∀ u, 0 ≤ Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2 := fun u =>
    mul_nonneg (Real.log_nonneg (by linarith [hq u])) (hEnn u)
  have h1 : ∫ u in S, Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2 ≤
      ∫ u : ℝ, Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2 :=
    setIntegral_le_integral hlogint (Filter.Eventually.of_forall hnn)
  have hlogδ : 0 ≤ Real.log (δ / lam) := Real.log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  have h2 : ∫ u in S, Real.log (δ / lam) * ‖hline f u‖ ^ 2 ≤
      ∫ u in S, Real.log (1 + |u| / lam) * ‖hline f u‖ ^ 2 := by
    refine setIntegral_mono_on (hE.integrableOn.const_mul _) hlogint.integrableOn hSm fun u hu => ?_
    have hu' : δ ≤ |u| := hu
    have : Real.log (δ / lam) ≤ Real.log (1 + |u| / lam) := by
      refine Real.log_le_log (by positivity) ?_
      have : δ / lam ≤ |u| / lam := div_le_div_of_nonneg_right hu' hlam.le
      linarith
    exact mul_le_mul_of_nonneg_right this (hEnn u)
  have h3 : Real.log (δ / lam) * (Real.pi * Q) ≤ ∫ u in S, Real.log (δ / lam) * ‖hline f u‖ ^ 2 := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmass hlogδ
  have hE2 := integral_E hf
  have : Real.log (δ / lam) * (Real.pi * Q) - K₀ * (2 * Real.pi * Q) ≤
      ∫ u : ℝ, (Real.log (1 + |u| / lam) - K₀) * ‖hline f u‖ ^ 2 := by
    rw [hsplit, hE2]; linarith
  nlinarith

end GppEcorrScaling

#print axioms GppEcorrScaling.rhoBar_lower
#print axioms GppEcorrScaling.rhoBar_abs_le
#print axioms GppEcorrScaling.integral_E
#print axioms GppEcorrScaling.mass_away
#print axioms GppEcorrScaling.rhoBar_blowup
