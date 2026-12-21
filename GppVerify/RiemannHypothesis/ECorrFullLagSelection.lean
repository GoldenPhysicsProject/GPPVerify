/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ECorrConcretePackets
import GppVerify.RiemannHypothesis.ContourLimit
import GppVerify.RiemannHypothesis.ECorrRhoBarPole
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic

open Complex MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology GppMeyerSpectralWeil GppPacketPairing
  GppArchimedeanId GppPinCelestial GppECorrOperatorWeight GppECorrWeightUniqueness
  GppECorrConcretePackets GppWindowCancellation

namespace GppECorrFullLagSelection

theorem charFun_eq_zero_of_cos {g : ℝ → ℝ} (hg : Integrable g)
    (hev : ∀ r, g (-r) = g r) (h : ∀ a : ℝ, ∫ r, g r * Real.cos (a * r) = 0) (t : ℝ) :
    ∫ x : ℝ, (g x : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) = 0 := by
  have hc : Integrable (fun x : ℝ => g x * Real.cos (t * x)) :=
    hg.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simpa using Real.abs_cos_le_one (t * x))
  have hs : Integrable (fun x : ℝ => g x * Real.sin (t * x)) :=
    hg.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simpa using Real.abs_sin_le_one (t * x))
  have hsin : ∫ x : ℝ, g x * Real.sin (t * x) = 0 := by
    have h1 : ∫ x : ℝ, g (-x) * Real.sin (t * (-x)) = ∫ x : ℝ, g x * Real.sin (t * x) :=
      integral_neg_eq_self (fun x : ℝ => g x * Real.sin (t * x)) volume
    have h2 : ∫ x : ℝ, g (-x) * Real.sin (t * (-x)) = -∫ x : ℝ, g x * Real.sin (t * x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hev x, mul_neg, Real.sin_neg]
    linarith
  have hsplit : ∀ x : ℝ, (g x : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) =
      ((g x * Real.cos (t * x) : ℝ) : ℂ) + ((g x * Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I]
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, h t, hsin]
  simp


/-- **L¹ cosine-transform uniqueness**: an even integrable real function whose cosine transform
vanishes at every lag is zero almost everywhere. -/
theorem ae_eq_zero_of_cos_transform {g : ℝ → ℝ} (hg : Integrable g)
    (hev : ∀ r, g (-r) = g r) (h : ∀ a : ℝ, ∫ r, g r * Real.cos (a * r) = 0) :
    g =ᵐ[volume] 0 := by
  have hp : Integrable (fun x => max (g x) 0) := hg.pos_part
  have hm : Integrable (fun x => max (-g x) 0) := hg.neg_part
  have hfp : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (max (g x) 0)) :=
    isFiniteMeasure_withDensity_ofReal hp.2
  have hfm : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (max (-g x) 0)) :=
    isFiniteMeasure_withDensity_ofReal hm.2
  have hcf : ∀ (u : ℝ → ℝ), Integrable u → (∀ x, 0 ≤ u x) → ∀ t : ℝ,
      charFun (volume.withDensity fun x => ENNReal.ofReal (u x)) t =
        ∫ x : ℝ, (u x : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) := by
    intro u hu hu0 t
    rw [charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (u x))
        (ENNReal.measurable_ofReal.comp_aemeasurable hu.aemeasurable)
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hu0 x), Complex.real_smul]
  have heq : volume.withDensity (fun x => ENNReal.ofReal (max (g x) 0)) =
      volume.withDensity (fun x => ENNReal.ofReal (max (-g x) 0)) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hcf _ hp (fun x => le_max_right _ _), hcf _ hm (fun x => le_max_right _ _)]
    have hk := charFun_eq_zero_of_cos hg hev h t
    have hbd : ∀ (u : ℝ → ℝ), Integrable u → Integrable
        (fun x : ℝ => (u x : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I)) := by
      intro u hu
      refine hu.ofReal.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      have : ‖Complex.exp ((t : ℂ) * x * Complex.I)‖ = 1 := by
        rw [show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp [this]
    have hsub : ∀ x : ℝ, (g x : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) =
        ((max (g x) 0 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) -
          ((max (-g x) 0 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) := by
      intro x
      rw [← sub_mul]
      congr 1
      rw [← Complex.ofReal_sub]
      congr 1
      rcases le_total (g x) 0 with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    simp_rw [hsub] at hk
    rw [integral_sub (hbd _ hp) (hbd _ hm)] at hk
    exact sub_eq_zero.mp hk
  have hae := (withDensity_eq_iff_of_sigmaFinite (μ := volume)
    (ENNReal.measurable_ofReal.comp_aemeasurable hp.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable)).mp heq
  filter_upwards [hae] with x hx
  simp only [Pi.zero_apply, Function.comp] at hx ⊢
  rcases lt_trichotomy (g x) 0 with h0 | h0 | h0
  · exfalso
    rw [max_eq_right h0.le, ENNReal.ofReal_zero, max_eq_left (by linarith)] at hx
    have := ENNReal.ofReal_pos.mpr (show 0 < -g x by linarith)
    rw [← hx] at this
    exact lt_irrefl _ this
  · exact h0
  · exfalso
    rw [max_eq_left h0.le, max_eq_right (by linarith), ENNReal.ofReal_zero] at hx
    have := ENNReal.ofReal_pos.mpr h0
    rw [hx] at this
    exact lt_irrefl _ this


/-! ### The core profile: evenness and a null real zero set -/

/-- For a real test function the critical-line transform is conjugate-symmetric in `r`. -/
theorem hline_neg (g : ℝ → ℝ) (r : ℝ) : hline g (-r) = starRingEnd ℂ (hline g r) := by
  unfold hline spectralTransform
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_sub, map_add,
    map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

/-- The squared modulus of the critical-line transform of a real function is even. -/
theorem norm_hline_neg (g : ℝ → ℝ) (r : ℝ) : ‖hline g (-r)‖ = ‖hline g r‖ := by
  rw [hline_neg, Complex.norm_conj]

/-- The critical-line transform is the restriction to `ℝ` of an entire function. -/
theorem differentiable_hlineExt {g : ℝ → ℝ} (hg : IsTestFunction g) :
    Differentiable ℂ (fun z : ℂ => spectralTransform g ((1 / 2 : ℂ) + z * Complex.I)) :=
  (GppContourLimit.differentiable_spectralTransform hg).comp (by fun_prop)

/-- **The real zero set of a nonzero core profile transform is countable.** -/
theorem countable_zeros_hline {g : ℝ → ℝ} (hg : IsTestFunction g) (r₀ : ℝ)
    (h₀ : hline g r₀ ≠ 0) : {r : ℝ | hline g r = 0}.Countable := by
  set H : ℂ → ℂ := fun z => spectralTransform g ((1 / 2 : ℂ) + z * Complex.I) with hH
  have hHd : Differentiable ℂ H := differentiable_hlineExt hg
  have han : AnalyticOnNhd ℝ (fun r : ℝ => H (r : ℂ)) Set.univ := fun r _ =>
    ((hHd.analyticAt (r : ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt r)
  have hne := han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  rcases hne with h0 | hne
  · exact absurd (h0 (Set.mem_univ r₀)) h₀
  · have hmem : {r : ℝ | H (r : ℂ) = 0}ᶜ ∈ codiscrete ℝ := hne
    obtain ⟨-, hd⟩ := compl_mem_codiscrete_iff.mp hmem
    show {r : ℝ | H (r : ℂ) = 0}.Countable
    have := hd.to_subtype
    have : SeparableSpace ↥{r : ℝ | H (r : ℂ) = 0} := inferInstance
    exact Set.countable_coe_iff.mp (separableSpace_iff_countable.mp this)

/-- The real zero set of a nonzero core profile transform is Lebesgue-null. -/
theorem volume_zeros_hline {g : ℝ → ℝ} (hg : IsTestFunction g) (r₀ : ℝ)
    (h₀ : hline g r₀ ≠ 0) : volume {r : ℝ | hline g r = 0} = 0 :=
  (countable_zeros_hline hg r₀ h₀).measure_zero _

/-! ### Full-lag selection -/

/-- **Full-lag selection (almost everywhere form).** For one core profile `f` with a nonzero
critical-line transform value, two even weights whose `f`-weighted integrands are each integrable
and whose concrete packets agree at every lag are equal almost everywhere.

The per-weight integrability hypotheses `hi₁`, `hi₂` are part of the statement: the packet
integral is a Bochner integral, and its splitting into the two weights needs each piece
integrable. -/
theorem fullLag_selection_ae (f : WindowCore) (hf : ∃ r₀, hline f.1 r₀ ≠ 0) {w₁ w₂ : ℝ → ℝ}
    (he₁ : ∀ r, w₁ (-r) = w₁ r) (he₂ : ∀ r, w₂ (-r) = w₂ r)
    (hi₁ : Integrable (fun r : ℝ => w₁ r * ‖hline f.1 r‖ ^ 2))
    (hi₂ : Integrable (fun r : ℝ => w₂ r * ‖hline f.1 r‖ ^ 2))
    (h : ∀ a : ℝ, concretePacket f a w₁ = concretePacket f a w₂) :
    ∀ᵐ r : ℝ ∂volume, w₁ r = w₂ r := by
  obtain ⟨r₀, hr₀⟩ := hf
  set g : ℝ → ℝ := fun r => (w₁ r - w₂ r) * ‖hline f.1 r‖ ^ 2 with hgdef
  have hgi : Integrable g := by
    refine (hi₁.sub hi₂).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [hgdef, Pi.sub_apply]; ring
  have hgev : ∀ r, g (-r) = g r := by
    intro r
    simp only [hgdef, he₁ r, he₂ r, norm_hline_neg]
  have hbd : ∀ (w : ℝ → ℝ) (a : ℝ), Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2) →
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2 * Real.cos (a * r)) := by
    intro w a hw
    exact hw.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun r => by
      simpa using Real.abs_cos_le_one (a * r))
  have hcos : ∀ a : ℝ, ∫ r, g r * Real.cos (a * r) = 0 := by
    intro a
    have h1 : ∫ r, g r * Real.cos (a * r) =
        concretePacket f a w₁ - concretePacket f a w₂ := by
      unfold concretePacket
      rw [← integral_sub (hbd _ a hi₁) (hbd _ a hi₂)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      simp only [hgdef]; ring
    rw [h1, h a, sub_self]
  have hg0 := ae_eq_zero_of_cos_transform hgi hgev hcos
  have hnull := volume_zeros_hline f.2.1 r₀ hr₀
  have hnz : ∀ᵐ r : ℝ ∂volume, hline f.1 r ≠ 0 := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [hg0, hnz] with r hr hz
  have hpos : 0 < ‖hline f.1 r‖ ^ 2 := by positivity
  have : (w₁ r - w₂ r) * ‖hline f.1 r‖ ^ 2 = 0 := hr
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 hpos.ne'

/-- **Full-lag selection (everywhere form).** Under continuity of both weights the almost-every
equality is an equality of functions. -/
theorem fullLag_selection (f : WindowCore) (hf : ∃ r₀, hline f.1 r₀ ≠ 0) {w₁ w₂ : ℝ → ℝ}
    (he₁ : ∀ r, w₁ (-r) = w₁ r) (he₂ : ∀ r, w₂ (-r) = w₂ r)
    (hc₁ : Continuous w₁) (hc₂ : Continuous w₂)
    (hi₁ : Integrable (fun r : ℝ => w₁ r * ‖hline f.1 r‖ ^ 2))
    (hi₂ : Integrable (fun r : ℝ => w₂ r * ‖hline f.1 r‖ ^ 2))
    (h : ∀ a : ℝ, concretePacket f a w₁ = concretePacket f a w₂) :
    w₁ = w₂ :=
  Continuous.ae_eq_iff_eq volume hc₁ hc₂ |>.mp (fullLag_selection_ae f hf he₁ he₂ hi₁ hi₂ h)

/-- **Vacuum selection.** Against one nonzero core profile, a continuous even weight with an
integrable `f`-weighted integrand whose concrete packets agree with those of `ρ̄` at every lag is
`ρ̄` itself, and therefore satisfies `e_corr`. -/
theorem fullLag_vacuum (f : WindowCore) (hf : ∃ r₀, hline f.1 r₀ ≠ 0) {w : ℝ → ℝ}
    (he : ∀ r, w (-r) = w r) (hc : Continuous w)
    (hi : Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2))
    (h : ∀ a : ℝ, concretePacket f a w = concretePacket f a rhoBar) :
    w = rhoBar ∧ ECorrWeight w := by
  have hρ : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) :=
    (integrable_sq_rhoBar f.2.1).congr (Filter.Eventually.of_forall fun r => by ring)
  have hw : w = rhoBar := fullLag_selection f hf he rhoBar_neg hc continuous_rhoBar hi hρ h
  exact ⟨hw, hw ▸ eCorrWeight_rhoBar⟩

/-! ### Sewing data without an entire-extension field -/

/-- **Sewing data, regularity form.** The weight is even, continuous, and has an integrable
`f`-weighted integrand; the lag transform is the concrete packet at every lag. Unlike
`SewingOperatorData`, there is no entire-extension field, so `ρ̄` (a digamma combination, meromorphic
with poles at `±i/2`) is admissible. -/
structure SewingData (f : WindowCore) where
  weight : ℝ → ℝ
  even : ∀ r : ℝ, weight (-r) = weight r
  continuous : Continuous weight
  integrable : Integrable (fun r : ℝ => weight r * ‖hline f.1 r‖ ^ 2)
  lagTransform : ℝ → ℝ
  lagTransform_eq : ∀ a : ℝ, lagTransform a = concretePacket f a weight

/-- **The vacuum sewing datum**: weight `ρ̄`. -/
noncomputable def vacuumSewing (f : WindowCore) : SewingData f where
  weight := rhoBar
  even := rhoBar_neg
  continuous := continuous_rhoBar
  integrable := (integrable_sq_rhoBar f.2.1).congr (Filter.Eventually.of_forall fun r => by ring)
  lagTransform := fun a => concretePacket f a rhoBar
  lagTransform_eq := fun _ => rfl

/-- **Selection among sewing data**: equal lag transforms against a nonzero core profile force
equal weights. -/
theorem SewingData.weight_eq_of_lagTransform_eq {f : WindowCore} (hf : ∃ r₀, hline f.1 r₀ ≠ 0)
    (D E : SewingData f) (h : ∀ a : ℝ, D.lagTransform a = E.lagTransform a) :
    D.weight = E.weight :=
  fullLag_selection f hf D.even E.even D.continuous E.continuous D.integrable E.integrable
    (fun a => by rw [← D.lagTransform_eq, ← E.lagTransform_eq]; exact h a)

/-- Any sewing datum whose lag transform is the vacuum's has weight `ρ̄` and satisfies
`e_corr`. -/
theorem SewingData.vacuum_of_lagTransform_eq {f : WindowCore} (hf : ∃ r₀, hline f.1 r₀ ≠ 0)
    (D : SewingData f) (h : ∀ a : ℝ, D.lagTransform a = (vacuumSewing f).lagTransform a) :
    D.weight = rhoBar ∧ ECorrWeight D.weight := by
  have hw : D.weight = rhoBar := D.weight_eq_of_lagTransform_eq hf (vacuumSewing f) h
  exact ⟨hw, hw ▸ eCorrWeight_rhoBar⟩

/-- **The old structure cannot carry `ρ̄`.** No `SewingOperatorData` has weight `ρ̄`: its
`analytic` field would give `SelectorData rhoBar n`, which has no instance
(`not_selectorData_rhoBar`). -/
theorem no_sewingOperatorData_rhoBar (f : WindowCore) :
    ¬ ∃ D : SewingOperatorData f, D.weight = rhoBar := by
  rintro ⟨D, hD⟩
  obtain ⟨n, hn⟩ := D.analytic
  exact GppECorrRhoBarPole.not_selectorData_rhoBar n (hD ▸ hn)

end GppECorrFullLagSelection
