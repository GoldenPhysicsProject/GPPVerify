/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.IdeleMeasure
import GppVerify.RiemannHypothesis.TateGlobalGeneral
import GppVerify.RiemannHypothesis.TateGaussian

/-!
# Tate's idèle integral for `ℚ` and its unfolded (Meyer) form

For `f` on the adèles of `ℚ` invariant under the finite unit idèles `∏ℤ_p^×` (`ZhatInv`), the Tate zeta integral over the
idèles `Z(f, s) = ∫_{𝔸ˣ} f(a) |a|^s d^×a` (`tateIntegrand`, against `muIdele = d^×x ⊗ Haar(𝔸_fˣ)`) is
`vol(∏ℤ_p^×) · tateZeta f s`, where `tateZeta f s = ∫_0^∞ E f(x) x^{s-1} dx` is the Mellin transform of Meyer's
averaging map.

* `lintegral_hInf_pos`, `integral_hInf_pos`: `∫_{ℝ₊} g dμ_∞ = ∫_0^∞ g(x) dx/x`.
* `lintegral_fundDom_realFun`, `integral_fundDom_realFun'`: a function of the real part, integrated over
  `fundDom = ℝ₊ × ∏ℤ_p^×`, is `vol(∏ℤ_p^×) · ∫_{ℝ₊} g dμ_∞`.
* `tateIntegrand_diag_mul`: on `fundDom`, `f(diag q · d) |diag q · d|^s = f((x, 1) q) x^s`.
* **`integral_tateIntegrand_eq`**: if the idèle integrand is integrable, its integral is
  `vol(∏ℤ_p^×) · tateZeta f s` (unfolding over `ℚˣ`, `integral_idele_eq_tsum`, then Fubini on the product measure).
* `evenMajorant`, `lintegral_scaled_bound`, `summable_abs_mul_rpow`: the Mellin and lattice-sum estimates that make
  the integrand integrable for `Re s > 1` and `f = φ ⊗ g`.
* **`integral_tateIntegrand_pureTensor`**: for `g` Schwartz–Bruhat and `∏ℤ_p^×`-invariant and `Re s > 1`,
  `∫_{𝔸ˣ} (φ ⊗ g)(a) |a|^s d^×a = vol(∏ℤ_p^×) · tateZeta (φ ⊗ g) s`.
* **`integral_tateIntegrand_zeta`**: for even Schwartz `φ`, the integral of `φ ⊗ 1_{∏ℤ_p}` is
  `vol(∏ℤ_p^×) · 2 ζ(s) · Mellin(φ)(s)`; **`integral_tateIntegrand_gaussian`**: for the Gaussian it is
  `vol(∏ℤ_p^×) · completedRiemannZeta s`.

The statements cover the `∏ℤ_p^×`-invariant class; for a `∏ℤ_p^×`-variant `g` the idèle integral is the
`∏ℤ_p^×`-average of `tateZeta` of the dilates `(1, u) · f` (the Dirichlet-character-twisted pieces).
No `sorry`, no axiom.
-/

open MeasureTheory Set ENNReal MeasureTheory.Measure GppIdeleQ GlobalTate.Poisson GlobalTate.General
  GlobalTate.Meyer GlobalTate.Theta Rat.FiniteAdeleRing IsDedekindDomain
open scoped SchwartzMap

namespace GppIdeleQ

open Classical

/-- The positive real units. -/
def posUnits : Set ℝˣ := {x : ℝˣ | 0 < (x : ℝ)}

theorem image_val_posUnits : (Units.val : ℝˣ → ℝ) '' posUnits = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hy; exact ⟨Units.mk0 y hy.ne', hy, rfl⟩

/-- `∫⁻_{ℝ₊} g dμ_∞ = ∫⁻_0^∞ g(x) / x dx`. -/
theorem lintegral_hInf_pos (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in posUnits, g (x : ℝ) ∂hInf = ∫⁻ x in Ioi (0 : ℝ), g x * ENNReal.ofReal x⁻¹ := by
  have hpos : MeasurableSet posUnits := measurableSet_Ioi.preimage measurable_val_units
  have hE := measurableEmbedding_units_val
  have h1 : ∫⁻ x in posUnits, g (x : ℝ) ∂hInf = ∫⁻ y in Ioi (0 : ℝ),
      g y ∂((volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹)) := by
    unfold hInf
    rw [hE.restrict_comap, image_val_posUnits]
    set ν := (volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹) with hν
    have hmap : ((ν.restrict (Ioi 0)).comap (Units.val : ℝˣ → ℝ)).map (Units.val : ℝˣ → ℝ) = ν.restrict (Ioi 0) := by
      rw [hE.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ⟨Units.mk0 x hx.ne', rfl⟩)
    rw [← hE.lintegral_map, hmap]
  rw [h1, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) hg measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [Pi.mul_apply]
  rw [abs_of_pos hx, mul_comm]

/-- `∫_{ℝ₊} g dμ_∞ = ∫_0^∞ g(x) / x dx` (Bochner). -/
theorem integral_hInf_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x in posUnits, g (x : ℝ) ∂hInf = ∫ x in Ioi (0 : ℝ), x⁻¹ • g x := by
  have hE := measurableEmbedding_units_val
  unfold hInf
  rw [hE.restrict_comap, image_val_posUnits]
  set ν := (volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹) with hν
  have hmap : ((ν.restrict (Ioi 0)).comap (Units.val : ℝˣ → ℝ)).map (Units.val : ℝˣ → ℝ) = ν.restrict (Ioi 0) := by
    rw [hE.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ⟨Units.mk0 x hx.ne', rfl⟩)
  rw [← hE.integral_map, hmap, hν, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  rw [abs_of_pos hx', ENNReal.toReal_ofReal (inv_nonneg.2 hx'.le)]

theorem fundDom_eq : fundDom = posUnits ×ˢ (unitBall.units : Set Afˣ) := rfl

theorem measurableSet_posUnits : MeasurableSet posUnits := measurableSet_Ioi.preimage measurable_val_units

/-- Integrating a function of the real part over `fundDom`: `vol(∏ℤ_p^×) · ∫_{ℝ₊} g dμ_∞`. -/
theorem lintegral_fundDom_realFun (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ d in fundDom, g (d.1 : ℝ) ∂muIdele = hFin (unitBall.units : Set Afˣ) * ∫⁻ x in posUnits, g (x : ℝ) ∂hInf := by
  have hm : Measurable fun z : Idele => g (z.1 : ℝ) := (hg.comp measurable_val_units).comp measurable_fst
  rw [fundDom_eq, muIdele, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have h := lintegral_mul_const (μ := hInf.restrict posUnits) (hFin (unitBall.units : Set Afˣ))
    (hg.comp measurable_val_units)
  simp only [Function.comp] at h
  rw [h, mul_comm]

instance : IsFiniteMeasure (hFin.restrict (unitBall.units : Set Afˣ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_unitIdeles.measure_lt_top⟩

theorem integral_fundDom_realFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E)
    (hg : Integrable (fun x : ℝˣ => g (x : ℝ)) (hInf.restrict posUnits)) :
    ∫ d in fundDom, g (d.1 : ℝ) ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal • ∫ x in posUnits, g (x : ℝ) ∂hInf := by
  have hint : Integrable (fun z : Idele => g (z.1 : ℝ))
      ((hInf.restrict posUnits).prod (hFin.restrict (unitBall.units : Set Afˣ))) :=
    hg.comp_fst _
  rw [fundDom_eq, muIdele, ← Measure.prod_restrict, integral_prod _ hint]
  simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [integral_smul]

/-- Invariance of an adelic function under the finite unit idèles `∏ℤ_p^×`. -/
def ZhatInv (f : AQ → ℂ) : Prop :=
  ∀ u ∈ unitBall.units, ∀ r : ℝ, ∀ b : Af, f (r, (u : Af) * b) = f (r, b)

/-- The idèle integrand `a ↦ f(a) |a|^s`. -/
noncomputable def tateIntegrand (f : AQ → ℂ) (s : ℂ) (a : Idele) : ℂ :=
  f (ideleToAdele a) * ((ideleNorm a : ℝ) : ℂ) ^ s

theorem ideleNorm_diag_mul_fundDom (q : ℚˣ) {d : Idele} (hd : d ∈ fundDom) :
    ideleNorm (diag q * d) = (d.1 : ℝ) := by
  rw [map_mul, ideleNorm_diag, one_mul]
  show |(d.1 : ℝ)| * finNorm d.2 = _
  rw [finNorm_eq_one (lnorm_of_mem_units hd.2), mul_one, abs_of_pos hd.1]

theorem ideleToAdele_diag_mul (q : ℚˣ) (d : Idele) :
    ideleToAdele (diag q * d) = ((((q : ℚ) : ℝ) * (d.1 : ℝ), (algebraMap ℚ Af (q : ℚ)) * (d.2 : Af)) : AQ) := by
  simp [ideleToAdele, diag]

/-- On the fundamental domain, the integrand at `diag q · d` is `x^s · f((x,1) q)`. -/
theorem tateIntegrand_diag_mul {f : AQ → ℂ} (hf : ZhatInv f) (s : ℂ) (q : ℚˣ) {d : Idele}
    (hd : d ∈ fundDom) :
    tateIntegrand f s (diag q * d) =
      f (((d.1 : ℝ), (1 : Af)) * principal (q : ℚ)) * ((d.1 : ℝ) : ℂ) ^ s := by
  unfold tateIntegrand
  rw [ideleNorm_diag_mul_fundDom q hd, ideleToAdele_diag_mul]
  congr 1
  have h1 : (algebraMap ℚ Af (q : ℚ)) * (d.2 : Af) = (d.2 : Af) * algebraMap ℚ Af (q : ℚ) := mul_comm _ _
  rw [h1, hf d.2 hd.2 _ _, realMul_principal]
  rw [mul_comm]


/-- `integral_fundDom_realFun` without the integrability hypothesis. -/
theorem integral_fundDom_realFun' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) :
    ∫ d in fundDom, g (d.1 : ℝ) ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal • ∫ x in posUnits, g (x : ℝ) ∂hInf := by
  by_cases h0 : hFin (unitBall.units : Set Afˣ) = 0
  · have : hFin.restrict (unitBall.units : Set Afˣ) = 0 := by
      ext t ht
      rw [Measure.restrict_apply ht]
      exact measure_mono_null inter_subset_right h0
    rw [fundDom_eq, muIdele, ← Measure.prod_restrict, this, Measure.prod_zero]
    simp [h0]
  · by_cases hg : Integrable (fun x : ℝˣ => g (x : ℝ)) (hInf.restrict posUnits)
    · exact integral_fundDom_realFun g hg
    · have hnz : hFin.restrict (unitBall.units : Set Afˣ) ≠ 0 := by
        intro h
        apply h0
        have := congrArg (fun m => m univ) h
        simpa [Measure.restrict_apply_univ] using this
      have hni : ¬ Integrable (fun z : Idele => g (z.1 : ℝ))
          ((hInf.restrict posUnits).prod (hFin.restrict (unitBall.units : Set Afˣ))) := fun h =>
        hg ((Integrable.comp_fst_iff hnz).1 h)
      rw [fundDom_eq, muIdele, ← Measure.prod_restrict, integral_undef hni, integral_undef hg]
      simp

/-- The unfolding identity for `lintegral`. -/
theorem lintegral_idele_eq_tsum (F : Idele → ℝ≥0∞) :
    ∫⁻ a, F a ∂muIdele = ∑' q : ℚˣ, ∫⁻ d in fundDom, F (diag q * d) ∂muIdele := by
  have h := isFundamentalDomain_fundDom.lintegral_eq_tsum' F
  rw [h]
  rw [← ratEquiv.tsum_eq, ← (Equiv.inv ℚˣ).tsum_eq]
  refine tsum_congr fun q => ?_
  rw [ratEquiv_inv_apply]
  rfl

/-- **Conditional comparison.** If the idèle integrand is integrable, its integral is
`vol(∏ℤ_p^×) · tateZeta f s`. -/
theorem integral_tateIntegrand_eq {f : AQ → ℂ} (hfA : f ∈ AdelicSchwartz) (hfI : ZhatInv f) (s : ℂ)
    (hF : Integrable (tateIntegrand f s) muIdele) :
    ∫ a, tateIntegrand f s a ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal • GlobalTate.Zeta.tateZeta f s := by
  set F := tateIntegrand f s with hFdef
  have h1 := integral_idele_eq_tsum F hF
  -- integrability of each term on the fundamental domain
  have hint : ∀ q : ℚˣ, Integrable (fun d => F (diag q * d)) (muIdele.restrict fundDom) := fun q =>
    ((measurePreserving_mul_left muIdele (diag q)).integrable_comp_of_integrable hF).integrableOn
  -- summability of the norms of the integrals
  have hfin : ∑' q : ℚˣ, ∫⁻ d in fundDom, ‖F (diag q * d)‖ₑ ∂muIdele ≠ ∞ := by
    rw [← lintegral_idele_eq_tsum (fun a => ‖F a‖ₑ)]
    exact hF.2.ne
  have hsum : Summable fun q : ℚˣ => ∫ d, ‖F (diag q * d)‖ ∂(muIdele.restrict fundDom) := by
    have h2 := ENNReal.summable_toReal hfin
    refine h2.congr fun q => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hint q)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)
  have hHas := hasSum_integral_of_summable_integral_norm hint hsum
  have hpt : ∀ d ∈ fundDom, ∑' q : ℚˣ, F (diag q * d) =
      GlobalTate.Zeta.meyerReal f (d.1 : ℝ) * ((d.1 : ℝ) : ℂ) ^ s := by
    intro d hd
    have hx : (d.1 : ℝ) ≠ 0 := hd.1.ne'
    have hterm : ∀ q : ℚˣ, F (diag q * d) =
        f (((d.1 : ℝ), (1 : Af)) * principal (q : ℚ)) * ((d.1 : ℝ) : ℂ) ^ s := fun q =>
      tateIntegrand_diag_mul hfI s q hd
    simp_rw [hterm]
    rw [tsum_mul_right]
    congr 1
    rw [GlobalTate.Zeta.meyerReal_eq _ hx, meyerAvgIdele_eq_tsum_ne hfA, ideleToAdele_realIdele]
    have hsupp : Function.support (fun q : ℚ =>
        if q = 0 then (0 : ℂ) else f (((d.1 : ℝ), (1 : Af)) * principal q)) ⊆
        Set.range ((↑) : ℚˣ → ℚ) := by
      intro q hq
      have : q ≠ 0 := fun h => hq (by simp [h])
      exact ⟨Units.mk0 q this, rfl⟩
    rw [← Function.Injective.tsum_eq Units.val_injective hsupp]
    refine tsum_congr fun q => ?_
    simp [q.ne_zero]
  have h2 : ∑' q : ℚˣ, ∫ d in fundDom, F (diag q * d) ∂muIdele =
      ∫ d in fundDom, GlobalTate.Zeta.meyerReal f (d.1 : ℝ) * ((d.1 : ℝ) : ℂ) ^ s ∂muIdele := by
    rw [hHas.tsum_eq]
    exact setIntegral_congr_fun measurableSet_fundDom fun d hd => hpt d hd
  rw [h1, h2, integral_fundDom_realFun' (fun x : ℝ => GlobalTate.Zeta.meyerReal f x * (x : ℂ) ^ s),
    integral_hInf_pos (fun x : ℝ => GlobalTate.Zeta.meyerReal f x * (x : ℂ) ^ s)]
  congr 1
  unfold GlobalTate.Zeta.tateZeta mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  simp only [smul_eq_mul, Complex.real_smul]
  rw [Complex.cpow_sub _ _ hxc, Complex.cpow_one]
  push_cast
  field_simp

/-- `ψ(y) = ‖φ(y)‖ + ‖φ(−y)‖`, the even majorant of `‖φ‖`. -/
noncomputable def evenMajorant (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : ℝ := ‖φ y‖ + ‖φ (-y)‖

theorem evenMajorant_nonneg (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : 0 ≤ evenMajorant φ y := by
  unfold evenMajorant; positivity

theorem evenMajorant_neg (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : evenMajorant φ (-y) = evenMajorant φ y := by
  unfold evenMajorant; simp [add_comm]

theorem norm_le_evenMajorant (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : ‖φ y‖ ≤ evenMajorant φ y := by
  unfold evenMajorant; linarith [norm_nonneg (φ (-y))]

theorem continuous_evenMajorant (φ : 𝓢(ℝ, ℂ)) : Continuous (evenMajorant φ) := by
  unfold evenMajorant
  exact (φ.continuous.norm).add (φ.continuous.comp continuous_neg).norm

/-- The Mellin integral of the even majorant is finite. -/
theorem integrableOn_evenMajorant_mellin (φ : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun y : ℝ => y ^ (σ - 1) * evenMajorant φ y) (Ioi 0) := by
  have hmeas : ∀ ψ : 𝓢(ℝ, ℂ), AEStronglyMeasurable (fun x : ℝ => ψ x) (volume.restrict (Ioi (0 : ℝ))) :=
    fun ψ => ψ.continuous.aestronglyMeasurable
  have hnorm : ∀ ψ : 𝓢(ℝ, ℂ), IntegrableOn (fun y : ℝ => y ^ (σ - 1) * ‖ψ y‖) (Ioi 0) := by
    intro ψ
    have := GlobalTate.Zeta.mellinConvergent_schwartz ψ (s := (σ : ℂ)) (by simpa using hσ)
    have h := (mellin_convergent_iff_norm (f := fun x : ℝ => ψ x) (T := Ioi 0) (subset_refl _)
      measurableSet_Ioi (hmeas ψ) (s := (σ : ℂ))).1 this
    simpa using h
  have hφ := hnorm φ
  have hφ' := hnorm (SchwartzMap.affineComp φ (-1) (by norm_num) 0)
  have hφ'' : IntegrableOn (fun y : ℝ => y ^ (σ - 1) * ‖φ (-y)‖) (Ioi 0) := by
    refine hφ'.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp [SchwartzMap.affineComp_apply]
  refine (hφ.add hφ'').congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, evenMajorant]
  ring

/-- Scaling of a lintegral over the positive half-line. -/
theorem lintegral_Ioi_comp_mul_left (G : ℝ → ℝ≥0∞) (hG : Measurable G) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), G (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ y in Ioi (0 : ℝ), G y := by
  have hm : Measurable (fun x : ℝ => c * x) := measurable_const_mul c
  have hpre : (fun x : ℝ => c * x) ⁻¹' Ioi 0 = Ioi 0 := by
    ext x; simp [hc]
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ)) measurableSet_Ioi hG hm
  rw [hpre, Real.map_volume_mul_left hc.ne', Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, abs_inv, abs_of_pos hc] at h
  exact h.symm

/-- **The scaled Mellin bound.** `∫_0^∞ x^{σ-1} ‖φ(x q)‖ dx ≤ |q|^{-σ} ∫_0^∞ y^{σ-1} ψ(y) dy`. -/
theorem lintegral_scaled_bound (φ : 𝓢(ℝ, ℂ)) (σ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (σ - 1) * ‖φ (x * q)‖) ≤
      ENNReal.ofReal (|q| ^ (-σ)) * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 1) * evenMajorant φ y) := by
  have hc : 0 < |q| := abs_pos.2 hq
  set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y ^ (σ - 1) * evenMajorant φ y) with hG
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_id.pow_const _).mul (continuous_evenMajorant φ).measurable
  have h1 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (x ^ (σ - 1) * ‖φ (x * q)‖) ≤
      ENNReal.ofReal (|q| ^ (-(σ - 1))) * G (|q| * x) := by
    intro x hx
    have hx' : 0 < x := hx
    rw [hG]
    simp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : x ^ (σ - 1) = |q| ^ (-(σ - 1)) * (|q| * x) ^ (σ - 1) := by
      rw [Real.mul_rpow hc.le hx'.le, ← mul_assoc, ← Real.rpow_add hc]
      simp
    have hψ : ‖φ (x * q)‖ ≤ evenMajorant φ (|q| * x) := by
      refine (norm_le_evenMajorant φ _).trans ?_
      rcases lt_or_gt_of_ne hq with h | h
      · rw [abs_of_neg h, show x * q = -(-q * x) by ring, evenMajorant_neg]
      · rw [abs_of_pos h, mul_comm]
    calc x ^ (σ - 1) * ‖φ (x * q)‖
        ≤ x ^ (σ - 1) * evenMajorant φ (|q| * x) :=
          mul_le_mul_of_nonneg_left hψ (Real.rpow_nonneg hx'.le _)
      _ = |q| ^ (-(σ - 1)) * ((|q| * x) ^ (σ - 1) * evenMajorant φ (|q| * x)) := by
          rw [hrpow]; ring
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (σ - 1) * ‖φ (x * q)‖)
      ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (|q| ^ (-(σ - 1))) * G (|q| * x) :=
        setLIntegral_mono' measurableSet_Ioi h1
    _ = ENNReal.ofReal (|q| ^ (-(σ - 1))) * ∫⁻ x in Ioi (0 : ℝ), G (|q| * x) :=
        lintegral_const_mul _ (hGm.comp (measurable_const_mul _))
    _ = ENNReal.ofReal (|q| ^ (-σ)) * ∫⁻ y in Ioi (0 : ℝ), G y := by
        rw [lintegral_Ioi_comp_mul_left G hGm hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc]
        ring_nf

/-- The coset sum: `Σ_{m ∈ ℤ} |ρ + N m|^{-σ}` converges for `σ > 1`. -/
theorem summable_coset_rpow (ρ : ℚ) {N : ℕ} (hN : N ≠ 0) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun q : ℚˣ => (if ∃ m : ℤ, (q : ℚ) = ρ + N * m then (1 : ℝ) else 0) *
      |((q : ℚ) : ℝ)| ^ (-σ)) := by
  have hσ0 : 0 < σ := by linarith
  set H : ℚ → ℝ := fun q => (if ∃ m : ℤ, q = ρ + N * m then (1 : ℝ) else 0) * |(q : ℝ)| ^ (-σ) with hH
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  let e : ℤ → ℚ := fun m => ρ + N * m
  have he : Function.Injective e := by
    intro a b h
    have : (N : ℚ) * a = N * b := by simpa [e] using h
    exact_mod_cast mul_left_cancel₀ hN' this
  have hzero : ∀ q ∉ Set.range e, H q = 0 := by
    intro q hq
    simp only [hH]
    rw [if_neg, zero_mul]
    rintro ⟨m, hm⟩
    exact hq ⟨m, hm.symm⟩
  have hHe : ∀ m : ℤ, H (e m) = (ρ.den : ℝ) ^ σ * |((coordNum ρ N m : ℤ) : ℝ)| ^ (-σ) := by
    intro m
    simp only [hH]
    rw [if_pos ⟨m, rfl⟩, one_mul]
    have h1 : (((e m : ℚ)) : ℝ) = (coordNum ρ N m : ℝ) / ρ.den := by
      simpa [e] using coset_point_eq ρ N m
    rw [h1, abs_div, Nat.abs_cast, Real.div_rpow (abs_nonneg _) (Nat.cast_nonneg _),
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (abs_nonneg _)]
    rw [div_inv_eq_mul, mul_comm]
  have hsumm : Summable H := by
    rw [← he.summable_iff hzero]
    have hs : Summable (fun m : ℤ => |((coordNum ρ N m : ℤ) : ℝ)| ^ (-σ)) :=
      (Real.summable_abs_int_rpow hσ).comp_injective (coordNum_injective hN)
    exact (hs.mul_left ((ρ.den : ℝ) ^ σ)).congr fun m => (hHe m).symm
  exact hsumm.comp_injective Units.val_injective

/-- For a Schwartz–Bruhat `g`, `Σ_{q ∈ ℚˣ} |g(q)| |q|^{-σ}` converges for `σ > 1`. -/
theorem summable_abs_mul_rpow {g : Af → ℂ} (hg : IsSchwartzBruhat g) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun q : ℚˣ => ‖g (algebraMap ℚ Af (q : ℚ))‖ * |((q : ℚ) : ℝ)| ^ (-σ)) := by
  obtain ⟨N, hN, huni⟩ := exists_uniform_of_isLocallyConstant hg.1 hg.2
  obtain ⟨F, hF⟩ := exists_expansion hg.2 huni
  choose ρ hρ using fun cl : Af ⧸ natMulIntegralAddSubgroup N => exists_rat_sub_mem_natMulIntegral hN cl.out
  have hind : ∀ (cl : Af ⧸ natMulIntegralAddSubgroup N) (q : ℚ),
      cosetIndicator N cl.out (algebraMap ℚ Af q) = if ∃ m : ℤ, q = ρ cl + N * m then 1 else 0 := by
    intro cl q
    rw [cosetIndicator_eq_of_sub_mem (hρ cl)]
    simp only [cosetIndicator]
    by_cases h : ∃ m : ℤ, q = ρ cl + N * m
    · rw [if_pos h, Set.indicator_of_mem
        (show algebraMap ℚ Af q ∈ {y : Af | y - algebraMap ℚ Af (ρ cl) ∈ natMulIntegral N} from
          (rat_mem_coset_iff hN (ρ cl) q).2 h)]
    · rw [if_neg h, Set.indicator_of_notMem
        (show algebraMap ℚ Af q ∉ {y : Af | y - algebraMap ℚ Af (ρ cl) ∈ natMulIntegral N} from
          fun h' => h ((rat_mem_coset_iff hN (ρ cl) q).1 h'))]
  have hle : ∀ q : ℚˣ, ‖g (algebraMap ℚ Af (q : ℚ))‖ * |((q : ℚ) : ℝ)| ^ (-σ) ≤
      ∑ cl ∈ F, ‖g cl.out‖ * ((if ∃ m : ℤ, (q : ℚ) = ρ cl + N * m then (1 : ℝ) else 0) *
        |((q : ℚ) : ℝ)| ^ (-σ)) := by
    intro q
    have hnn : 0 ≤ |((q : ℚ) : ℝ)| ^ (-σ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [hF]
    simp_rw [hind]
    calc ‖∑ cl ∈ F, g cl.out * (if ∃ m : ℤ, (q : ℚ) = ρ cl + N * m then (1 : ℂ) else 0)‖ *
          |((q : ℚ) : ℝ)| ^ (-σ)
        ≤ (∑ cl ∈ F, ‖g cl.out * (if ∃ m : ℤ, (q : ℚ) = ρ cl + N * m then (1 : ℂ) else 0)‖) *
          |((q : ℚ) : ℝ)| ^ (-σ) := mul_le_mul_of_nonneg_right (norm_sum_le _ _) hnn
      _ = ∑ cl ∈ F, ‖g cl.out‖ * ((if ∃ m : ℤ, (q : ℚ) = ρ cl + N * m then (1 : ℝ) else 0) *
          |((q : ℚ) : ℝ)| ^ (-σ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun cl _ => ?_
        by_cases h : ∃ m : ℤ, (q : ℚ) = ρ cl + N * m <;> simp [h]
  refine Summable.of_nonneg_of_le (fun q => ?_) hle
    (summable_sum fun cl _ => (summable_coset_rpow (ρ cl) hN hσ).mul_left ‖g cl.out‖)
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)


/-! ### Integrability of the idèle integrand -/

/-- The finite idèle norm is measurable: it is constant on each translate `q · ∏ℤ_p^×`. -/
theorem measurable_finNorm : Measurable (finNorm : Afˣ → ℝ) := by
  intro B hB
  set piece : ℚˣ → Set Afˣ := fun q =>
    (fun u : Afˣ => FiniteAdeleRing.unitEmbedding ℤ ℚ q * u) '' (unitBall.units : Set Afˣ) with hpiece
  have hpm : ∀ q, MeasurableSet (piece q) := fun q =>
    (isCompact_unitIdeles.image (continuous_const.mul continuous_id)).isClosed.measurableSet
  have hval : ∀ q : ℚˣ, ∀ b ∈ piece q, finNorm b = |((q : ℚ) : ℝ)|⁻¹ := by
    rintro q b ⟨u, hu, rfl⟩
    rw [finNorm_mul, finNorm_rat, finNorm_eq_one (lnorm_of_mem_units hu), mul_one]
    push_cast
    rfl
  have : finNorm ⁻¹' B = ⋃ q : ℚˣ, {b | |((q : ℚ) : ℝ)|⁻¹ ∈ B} ∩ piece q := by
    ext b
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hb
      have hb' : b ∈ (Set.univ : Set Afˣ) := mem_univ _
      rw [afUnits_eq_iUnion] at hb'
      obtain ⟨q, hq⟩ := mem_iUnion.1 hb'
      exact ⟨q, by rw [← hval q b hq]; exact hb, hq⟩
    · rintro ⟨q, hqB, hq⟩
      rw [hval q b hq]; exact hqB
  rw [this]
  exact MeasurableSet.iUnion fun q => by
    by_cases h : |((q : ℚ) : ℝ)|⁻¹ ∈ B
    · simpa [h] using hpm q
    · simp [h]

theorem measurable_ideleNorm : Measurable (fun a : Idele => (ideleNorm a : ℝ)) := by
  show Measurable fun a : Idele => |(a.1 : ℝ)| * finNorm a.2
  exact (continuous_abs.measurable.comp (measurable_val_units.comp measurable_fst)).mul
    (measurable_finNorm.comp measurable_snd)

theorem measurable_tateIntegrand {f : AQ → ℂ} (hf : Measurable fun a : Idele => f (ideleToAdele a)) (s : ℂ) :
    Measurable (tateIntegrand f s) :=
  hf.mul ((Complex.measurable_ofReal.comp measurable_ideleNorm).pow_const s)

theorem measurable_pureTensor_idele (φ : 𝓢(ℝ, ℂ)) {g : Af → ℂ} (hg : IsSchwartzBruhat g) :
    Measurable fun a : Idele => pureTensor φ g (ideleToAdele a) := by
  have h1 : Measurable fun a : Idele => φ (a.1 : ℝ) :=
    φ.continuous.measurable.comp (measurable_val_units.comp measurable_fst)
  have h2 : Measurable fun a : Idele => g (a.2 : Af) :=
    (hg.1.continuous.comp Units.continuous_val).measurable.comp measurable_snd
  exact h1.mul h2

theorem zhatInv_pureTensor (φ : 𝓢(ℝ, ℂ)) {g : Af → ℂ}
    (hginv : ∀ u ∈ unitBall.units, ∀ b : Af, g ((u : Af) * b) = g b) : ZhatInv (pureTensor φ g) := by
  intro u hu r b
  simp [pureTensor, hginv u hu b]

/-- **The idèle integrand of `φ ⊗ g` is integrable for `Re s > 1`** (`g` Schwartz–Bruhat and `∏ℤ_p^×`-invariant). -/
theorem integrable_tateIntegrand_pureTensor (φ : 𝓢(ℝ, ℂ)) {g : Af → ℂ} (hg : IsSchwartzBruhat g)
    (hginv : ∀ u ∈ unitBall.units, ∀ b : Af, g ((u : Af) * b) = g b) {s : ℂ} (hs : 1 < s.re) :
    Integrable (tateIntegrand (pureTensor φ g) s) muIdele := by
  refine ⟨(measurable_tateIntegrand (measurable_pureTensor_idele φ hg) s).aestronglyMeasurable, ?_⟩
  have hZ := zhatInv_pureTensor φ hginv
  set σ := s.re with hσdef
  set K : ℝ≥0∞ := ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 1) * evenMajorant φ y) with hK
  have hKfin : K < ∞ := by
    have hI := integrableOn_evenMajorant_mellin φ (σ := σ) (by linarith)
    have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y ^ (σ - 1) * evenMajorant φ y := fun y hy =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (evenMajorant_nonneg φ y)
    exact hI.lintegral_lt_top
  -- the per-term bound
  have hterm : ∀ q : ℚˣ, ∫⁻ d in fundDom, ‖tateIntegrand (pureTensor φ g) s (diag q * d)‖ₑ ∂muIdele ≤
      hFin (unitBall.units : Set Afˣ) *
        (ENNReal.ofReal ‖g (algebraMap ℚ Af (q : ℚ))‖ *
          (ENNReal.ofReal (|((q : ℚ) : ℝ)| ^ (-σ)) * K)) := by
    intro q
    have hq : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
    set Gt : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ σ * ‖φ (x * ((q : ℚ) : ℝ))‖ *
      ‖g (algebraMap ℚ Af (q : ℚ))‖) with hGt
    have hGtm : Measurable Gt := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact (((measurable_id.pow_const _).mul
        (φ.continuous.norm.measurable.comp (measurable_id.mul measurable_const))).mul measurable_const)
    have ha : ∫⁻ d in fundDom, ‖tateIntegrand (pureTensor φ g) s (diag q * d)‖ₑ ∂muIdele =
        ∫⁻ d in fundDom, Gt (d.1 : ℝ) ∂muIdele := by
      refine setLIntegral_congr_fun measurableSet_fundDom fun d hd => ?_
      have hx : (0 : ℝ) < (d.1 : ℝ) := hd.1
      rw [tateIntegrand_diag_mul hZ s q hd, hGt]
      simp only [pureTensor]
      rw [realMul_principal]
      rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      congr 1
      dsimp only
      rw [hσdef]
      ring
    rw [ha, lintegral_fundDom_realFun Gt hGtm, lintegral_hInf_pos Gt hGtm]
    refine mul_le_mul' le_rfl ?_
    have hb : ∀ x ∈ Ioi (0 : ℝ), Gt x * ENNReal.ofReal x⁻¹ =
        ENNReal.ofReal ‖g (algebraMap ℚ Af (q : ℚ))‖ *
          ENNReal.ofReal (x ^ (σ - 1) * ‖φ (x * ((q : ℚ) : ℝ))‖) := by
      intro x hx
      have hx' : (0 : ℝ) < x := hx
      rw [hGt]
      simp only
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      have : x ^ σ * x⁻¹ = x ^ (σ - 1) := by
        rw [Real.rpow_sub_one hx'.ne']
        ring
      calc x ^ σ * ‖φ (x * ((q : ℚ) : ℝ))‖ * ‖g (algebraMap ℚ Af (q : ℚ))‖ * x⁻¹
          = (x ^ σ * x⁻¹) * ‖φ (x * ((q : ℚ) : ℝ))‖ * ‖g (algebraMap ℚ Af (q : ℚ))‖ := by ring
        _ = ‖g (algebraMap ℚ Af (q : ℚ))‖ * (x ^ (σ - 1) * ‖φ (x * ((q : ℚ) : ℝ))‖) := by
          rw [this]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hb, lintegral_const_mul _ (by
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((measurable_id.pow_const _).mul
        (φ.continuous.norm.measurable.comp (measurable_id.mul measurable_const))))]
    exact mul_le_mul' le_rfl (lintegral_scaled_bound φ σ hq)
  have hsum := summable_abs_mul_rpow hg (σ := σ) (by simpa using hs)
  have hnn : ∀ q : ℚˣ, 0 ≤ ‖g (algebraMap ℚ Af (q : ℚ))‖ * |((q : ℚ) : ℝ)| ^ (-σ) := fun q =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  show ∫⁻ a, ‖tateIntegrand (pureTensor φ g) s a‖ₑ ∂muIdele < ∞
  rw [lintegral_idele_eq_tsum]
  calc ∑' q : ℚˣ, ∫⁻ d in fundDom, ‖tateIntegrand (pureTensor φ g) s (diag q * d)‖ₑ ∂muIdele
      ≤ ∑' q : ℚˣ, hFin (unitBall.units : Set Afˣ) *
          (ENNReal.ofReal ‖g (algebraMap ℚ Af (q : ℚ))‖ *
            (ENNReal.ofReal (|((q : ℚ) : ℝ)| ^ (-σ)) * K)) := ENNReal.tsum_le_tsum hterm
    _ = hFin (unitBall.units : Set Afˣ) * (K * ENNReal.ofReal (∑' q : ℚˣ,
          ‖g (algebraMap ℚ Af (q : ℚ))‖ * |((q : ℚ) : ℝ)| ^ (-σ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun q => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
        ring
    _ < ∞ := by
        refine ENNReal.mul_lt_top (isCompact_unitIdeles.measure_lt_top) (ENNReal.mul_lt_top hKfin ?_)
        exact ENNReal.ofReal_lt_top

/-- `1_{∏ℤ_p}` is invariant under multiplication by `∏ℤ_p^×`. -/
theorem intIndicator_unit_mul (u : Afˣ) (hu : u ∈ unitBall.units) (b : Af) :
    intIndicator ((u : Af) * b) = intIndicator b := by
  have hmem : ((u : Af) * b ∈ intBox) ↔ (b ∈ intBox) := by
    simp only [intBox, Set.mem_ofPred_eq]
    refine forall_congr' fun v => ?_
    rw [mem_integers_iff, mem_integers_iff, show ((u : Af) * b) v = (u : Af) v * b v from rfl,
      lnorm_mul, lnorm_of_mem_units hu v, one_mul]
  unfold intIndicator
  by_cases h : b ∈ intBox
  · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (fun h' => h (hmem.1 h')), Set.indicator_of_notMem h]

/-- **Tate's idèle integral equals the unfolded Meyer form (pure tensors).** For `g` Schwartz–Bruhat and
`∏ℤ_p^×`-invariant and `Re s > 1`: `∫_{𝔸ˣ} (φ ⊗ g)(a) |a|^s d^×a = vol(∏ℤ_p^×) · tateZeta (φ ⊗ g) s`. -/
theorem integral_tateIntegrand_pureTensor (φ : 𝓢(ℝ, ℂ)) {g : Af → ℂ} (hg : IsSchwartzBruhat g)
    (hginv : ∀ u ∈ unitBall.units, ∀ b : Af, g ((u : Af) * b) = g b) {s : ℂ} (hs : 1 < s.re) :
    ∫ a, tateIntegrand (pureTensor φ g) s a ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal • GlobalTate.Zeta.tateZeta (pureTensor φ g) s :=
  integral_tateIntegrand_eq (pureTensor_mem hg) (zhatInv_pureTensor φ hginv) s
    (integrable_tateIntegrand_pureTensor φ hg hginv hs)

/-- **The classical Tate integral for `ζ`:** for `φ` even Schwartz and `Re s > 1`,
`∫_{𝔸ˣ} (φ ⊗ 1_{∏ℤ_p}) (a) |a|^s d^×a = vol(∏ℤ_p^×) · 2 ζ(s) · ∫_0^∞ φ(x) x^{s-1} dx`. -/
theorem integral_tateIntegrand_zeta (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ (-x) = φ x) {s : ℂ} (hs : 1 < s.re) :
    ∫ a, tateIntegrand (pureTensor φ intIndicator) s a ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal •
        (2 * riemannZeta s * mellin (fun x : ℝ => φ x) s) := by
  rw [integral_tateIntegrand_pureTensor φ isSchwartzBruhat_intIndicator intIndicator_unit_mul hs,
    GlobalTate.Zeta.tateZeta_pureTensor_even φ hφ hs]

/-- **The idèle integral of the Gaussian `⊗ 1_{∏ℤ_p}` is the completed Riemann zeta function** (times the volume of
`∏ℤ_p^×`), for `Re s > 1`. -/
theorem integral_tateIntegrand_gaussian {s : ℂ} (hs : 1 < s.re) :
    ∫ a, tateIntegrand (pureTensor GlobalTate.Gaussian.gaussianSchwartz intIndicator) s a ∂muIdele =
      (hFin (unitBall.units : Set Afˣ)).toReal • completedRiemannZeta s := by
  rw [integral_tateIntegrand_pureTensor _ isSchwartzBruhat_intIndicator intIndicator_unit_mul hs,
    GlobalTate.Gaussian.tateZeta_gaussian hs]

end GppIdeleQ

#print axioms GppIdeleQ.integral_tateIntegrand_eq
#print axioms GppIdeleQ.integrable_tateIntegrand_pureTensor
#print axioms GppIdeleQ.integral_tateIntegrand_pureTensor
#print axioms GppIdeleQ.integral_tateIntegrand_zeta
#print axioms GppIdeleQ.integral_tateIntegrand_gaussian
