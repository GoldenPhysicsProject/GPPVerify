/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.EcorrScalingEstimates
import GppVerify.RiemannHypothesis.PairingDensityAssembly

/-!
# No constant celestial weight on the whole pole-killed window class

`common_form` (`PacketPairingWeilForm`) writes both pairings on the pole-killed window class as
`(1/2π) ∫ w(t) ‖f̂(t)‖² dt`: the celestial packet pairing with the **constant** weight
`(2π)² c_χ`, the zero sum with `ρ̄(t) = Re ψ(¼ + it/2) − log π`. The identity of the two pairings on
the whole class is therefore the hypothesis `H_C` of `density_annihilator_two_moments`
(`PairingDensityAssembly`) with `D = C − ρ̄`.

* `no_constant_celestial_weight`: for **no** real `C` and **no** `L > 0` does
  `∫ (C − ρ̄(t)) ‖f̂(t)‖² dt = 0` hold for every real test function `f` supported in `[−L/2, L/2]` with
  `f̂(1) = 0` and `f̂(0) = 0`.

## Proof

By `density_annihilator_two_moments`, `T(φ) = ∫ (C − ρ̄) Re φ̂` vanishes on the even test functions
`φ` on `[−L/2, L/2]` with `∫ φ cosh(x/2) = 0 = ∫ φ x sinh(x/2)`. Those are the common kernel of two
linear forms `m₁, m₂` on the space `V` of even test functions on `[−L/2, L/2]`, so
`T = A m₁ + B m₂` for some constants `A, B` (`mem_span_of_iInf_ker_le_ker`). On the family
`φ_λ(x) = λ⁻¹ φ₀(x/λ)`, `φ₀ = autocorr f₀`, `m₁, m₂` stay bounded (the support is fixed and
`∫ |φ_λ| = ∫ |φ₀|`), so `T(φ_λ)` is bounded. But `φ̂_λ(t) = φ̂₀(λ t) = ‖f̂₀(λ t)‖²`,
`φ_λ(0) = λ⁻¹ ∫ f₀²`, and

`T(φ_λ) = 2π C φ_λ(0) − ∫ ρ̄(t) ‖f̂₀(λ t)‖² dt ≤ λ⁻¹ (2π C ∫ f₀² − m log(δ/λ) + K) → −∞`

by `rhoBar_blowup` (`EcorrScalingEstimates`). The contradiction needs no zero of `ζ`.

**Scope.** The statement is about the pairing identity on the whole window class with a constant
celestial weight; it does not concern smaller classes or a different celestial pairing.
-/

open MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppPacketPairing GppWindowCancellation GppPairingDensity
  GppPairingDensityMoment GppPairingDensityTwo GppEcorrScaling GppAutocorrTransport
  GppArithmeticReflection

namespace GppEcorrNoConstant

/-! ### The weight `D = C − ρ̄` -/

/-- The difference weight `D(t) = C − ρ̄(t)` of the two pairings. -/
noncomputable def D (C : ℝ) : ℝ → ℝ := fun t => C - rhoBar t

theorem measurable_D (C : ℝ) : Measurable (D C) :=
  (continuous_const.sub continuous_rhoBar).measurable

theorem polyBdd_D (C : ℝ) : PolyBdd (D C) := by
  obtain ⟨K₁, hK₁⟩ := rhoBar_abs_le
  have hK0 : 0 ≤ K₁ := by
    have := hK₁ 0
    simp only [abs_zero, add_zero] at this
    exact (abs_nonneg _).trans this
  refine ⟨|C| + K₁ + 1, 1, fun t => ?_⟩
  have h := hK₁ t
  have h2 : |C - rhoBar t| ≤ |C| + |rhoBar t| := abs_sub _ _
  simp only [D, pow_one]
  nlinarith [abs_nonneg t, abs_nonneg C]

theorem integrable_D_re (C : ℝ) {φ : ℝ → ℝ} (hφ : IsTestFunction φ) :
    Integrable (fun t : ℝ => D C t * (hline φ t).re) := by
  obtain ⟨c, N, hc⟩ := polyBdd_D C
  have hc0 : 0 ≤ c := by
    have h0 := hc 0
    have hpos : 0 < 1 + |(0 : ℝ)| ^ N := by positivity
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith [abs_nonneg (D C 0)]
  have hbd : Integrable (fun t : ℝ => c * (|t| ^ 0 * ‖hline φ t‖ + |t| ^ N * ‖hline φ t‖)) :=
    ((integrable_pow_mul_hline hφ 0).add (integrable_pow_mul_hline hφ N)).const_mul c
  refine hbd.mono' ((measurable_D C).aestronglyMeasurable.mul
    (Complex.continuous_re.comp (hline_continuous hφ)).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have h2 : |(hline φ t).re| ≤ ‖hline φ t‖ := Complex.abs_re_le_norm _
  rw [Real.norm_eq_abs, abs_mul]
  calc |D C t| * |(hline φ t).re| ≤ (c * (1 + |t| ^ N)) * ‖hline φ t‖ :=
        mul_le_mul (hc t) h2 (abs_nonneg _) (by positivity)
    _ = c * (|t| ^ 0 * ‖hline φ t‖ + |t| ^ N * ‖hline φ t‖) := by ring

/-! ### The space of admissible functions and the three linear forms -/

/-- Even real test functions vanishing outside `[−R, R]`. -/
def V (R : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | IsTestFunction φ ∧ (∀ x, φ (-x) = φ x) ∧ ∀ x, R < |x| → φ x = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨isTestFunction_add ha.1 hb.1, fun x => by simp [ha.2.1 x, hb.2.1 x],
      fun x hx => by simp [ha.2.2 x hx, hb.2.2 x hx]⟩
  zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun x => by simp, fun x _ => by simp⟩
  smul_mem' := fun c {a} ha =>
    ⟨isTestFunction_const_mul c ha.1, fun x => by simp [ha.2.1 x],
      fun x hx => by simp [ha.2.2 x hx]⟩

/-- `φ ↦ ∫ φ g` for a continuous `g`. -/
noncomputable def pairWith (R : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : V R →ₗ[ℝ] ℝ where
  toFun φ := ∫ x : ℝ, φ.1 x * g x
  map_add' a b := by
    have ia := GppPairingDensityGreen.integrable_cs_mul a.2.1.1.continuous hg a.2.1.2
    have ib := GppPairingDensityGreen.integrable_cs_mul b.2.1.1.continuous hg b.2.1.2
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add ia ib
  map_smul' c a := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

/-- `T(φ) = ∫ D Re φ̂`. -/
noncomputable def Tform (R C : ℝ) : V R →ₗ[ℝ] ℝ where
  toFun φ := ∫ t : ℝ, D C t * (hline φ.1 t).re
  map_add' a b := by
    have ia := integrable_D_re C a.2.1
    have ib := integrable_D_re C b.2.1
    have : ∀ t : ℝ, D C t * (hline (a + b : V R).1 t).re =
        D C t * (hline a.1 t).re + D C t * (hline b.1 t).re := fun t => by
      simp only [Submodule.coe_add]
      rw [show (a.1 + b.1 : ℝ → ℝ) = a.1 + b.1 from rfl, hline_add a.2.1 b.2.1, Complex.add_re]
      ring
    simp_rw [this]
    exact integral_add ia ib
  map_smul' c a := by
    have : ∀ t : ℝ, D C t * (hline (c • a : V R).1 t).re = c * (D C t * (hline a.1 t).re) := fun t => by
      simp only [Submodule.coe_smul]
      have h := hline_const_mul c a.1 t
      have e : (c • a.1 : ℝ → ℝ) = fun u => c * a.1 u := by funext u; simp
      rw [e, h, Complex.re_ofReal_mul]
      ring
    simp_rw [this]
    simp only [RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

/-- If `T` vanishes on the common kernel of `m₁, m₂`, then `T = A m₁ + B m₂`. -/
theorem exists_combination {R : ℝ} (T m₁ m₂ : V R →ₗ[ℝ] ℝ)
    (h : ∀ φ : V R, m₁ φ = 0 → m₂ φ = 0 → T φ = 0) :
    ∃ A B : ℝ, ∀ φ : V R, T φ = A * m₁ φ + B * m₂ φ := by
  have hmem : T ∈ Submodule.span ℝ (Set.range ![m₁, m₂]) := by
    refine mem_span_of_iInf_ker_le_ker fun φ hφ => ?_
    rw [Submodule.mem_iInf] at hφ
    have h0 : m₁ φ = 0 := hφ 0
    have h1 : m₂ φ = 0 := hφ 1
    exact h φ h0 h1
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c 0, c 1, fun φ => ?_⟩
  have := LinearMap.congr_fun hc φ
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul] at this
  linarith

/-! ### A bound for the two forms on `V` -/

theorem abs_pair_le (R : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : V R, |pairWith R g hg φ| ≤ B * ∫ x : ℝ, |φ.1 x| := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun φ => ?_⟩
  have hφc := φ.2.1.1.continuous
  have hint : Integrable (fun x : ℝ => |φ.1 x|) :=
    (hφc.integrable_of_hasCompactSupport φ.2.1.2).abs
  have hint2 := GppPairingDensityGreen.integrable_cs_mul hφc hg φ.2.1.2
  have : ‖∫ x : ℝ, φ.1 x * g x‖ ≤ ∫ x : ℝ, max B₀ 0 * |φ.1 x| := by
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : |x| ≤ R
    · have hgx : |g x| ≤ max B₀ 0 := by
        have := hB₀ x (by rw [mem_Icc]; exact abs_le.mp hx)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      calc |φ.1 x| * |g x| ≤ |φ.1 x| * max B₀ 0 := by gcongr
        _ = max B₀ 0 * |φ.1 x| := by ring
    · rw [φ.2.2.2 x (not_le.mp hx)]; simp
  rw [integral_const_mul] at this
  simpa [pairWith, Real.norm_eq_abs] using this

/-! ### The rescaled family -/

/-- `φ_λ(x) = λ⁻¹ g(x / λ)`. -/
noncomputable def scaled (g : ℝ → ℝ) (lam : ℝ) : ℝ → ℝ := fun x => (1 / lam) * g (x / lam)

theorem isTestFunction_scaled {g : ℝ → ℝ} (hg : IsTestFunction g) {lam : ℝ} (hlam : 0 < lam) :
    IsTestFunction (scaled g lam) := by
  have h1 : HasCompactSupport (fun x : ℝ => g (x / lam)) := by
    have := hg.2.comp_homeomorph (Homeomorph.mulRight₀ lam⁻¹ (inv_ne_zero hlam.ne'))
    simpa [Function.comp_def, div_eq_mul_inv] using this
  exact isTestFunction_const_mul (1 / lam) ⟨hg.1.comp (contDiff_id.div_const lam), h1⟩

theorem hline_scaled {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    hline (scaled g lam) t = hline g (lam * t) := by
  unfold hline spectralTransform scaled
  have key : ∀ x : ℝ, (((1 / lam * g (x / lam) : ℝ) : ℂ)) *
      Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 / 2) * (x : ℂ)) =
      ((1 / lam : ℝ) : ℂ) * ((fun y : ℝ => (g y : ℂ) *
        Complex.exp (((1 / 2 : ℂ) + ((lam * t : ℝ) : ℂ) * Complex.I - 1 / 2) * (y : ℂ)))
          (x / lam)) := by
    intro x
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    have e : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 / 2) * (x : ℂ) =
        ((1 / 2 : ℂ) + ((lam * t : ℝ) : ℂ) * Complex.I - 1 / 2) * ((x / lam : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    simp only
    rw [e]; push_cast; ring
  simp_rw [key]
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (g y : ℂ) *
    Complex.exp (((1 / 2 : ℂ) + ((lam * t : ℝ) : ℂ) * Complex.I - 1 / 2) * (y : ℂ))) lam,
    abs_of_pos hlam]
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp

theorem integral_abs_scaled (g : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, |scaled g lam x| = ∫ x : ℝ, |g x| := by
  have e : ∀ x : ℝ, |scaled g lam x| = (1 / lam) * (fun y : ℝ => |g y|) (x / lam) := fun x => by
    simp only [scaled, abs_mul, abs_of_pos (by positivity : 0 < 1 / lam)]
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => |g y|) lam, abs_of_pos hlam,
    smul_eq_mul]
  field_simp

/-! ### The generating test function -/

theorem rho_one_support : Function.support (rho 1 one_pos) = Metric.ball (0 : ℝ) 1 := by
  rw [rho, ContDiffBump.support_normed_eq]
  rfl

theorem integral_rho_sq_pos : 0 < ∫ u : ℝ, rho 1 one_pos u ^ 2 := by
  have hc := (isTestFunction_rho 1 one_pos).1.continuous
  have hcs := (isTestFunction_rho 1 one_pos).2
  have hcs2 : HasCompactSupport (fun u : ℝ => rho 1 one_pos u ^ 2) := by
    exact hcs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hint : Integrable (fun u : ℝ => rho 1 one_pos u ^ 2) :=
    (hc.pow 2).integrable_of_hasCompactSupport hcs2
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity) hint,
    Function.support_pow _ (by norm_num), rho_one_support, Real.volume_ball]
  simp

theorem autocorr_rho_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : autocorr (rho 1 one_pos) x = 0 := by
  unfold autocorr
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases h1 : 1 ≤ |y|
  · rw [rho_eq_zero 1 one_pos h1]; simp
  · by_cases h2 : 1 ≤ |y - x|
    · rw [rho_eq_zero 1 one_pos h2]; simp
    · exfalso
      have a1 : |y| < 1 := not_le.mp h1
      have a2 : |y - x| < 1 := not_le.mp h2
      have : |x| ≤ |y| + |y - x| := by
        calc |x| = |y - (y - x)| := by ring_nf
          _ ≤ |y| + |y - x| := abs_sub _ _
      linarith

/-- **No constant celestial weight on the whole pole-killed window class.** For no real `C` and no
`L > 0` does `∫ (C − ρ̄(t)) ‖f̂(t)‖² dt = 0` hold for every real test function `f` supported in
`[−L/2, L/2]` with `f̂(1) = 0` and `f̂(0) = 0`. -/
theorem no_constant_celestial_weight (C : ℝ) {L : ℝ} (hL : 0 < L)
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → spectralTransform f 0 = 0 →
        ∫ t : ℝ, (C - rhoBar t) * ‖hline f t‖ ^ 2 = 0) : False := by
  -- Step 1: the density theorem of PairingDensityAssembly
  have hann : ∀ φ : ℝ → ℝ, IsTestFunction φ → (∀ x, φ (-x) = φ x) →
      (∀ x : ℝ, L / 2 < |x| → φ x = 0) → ∫ x : ℝ, φ x * Real.cosh (x / 2) = 0 →
      ∫ x : ℝ, φ x * (x * Real.sinh (x / 2)) = 0 → ∫ t : ℝ, D C t * (hline φ t).re = 0 :=
    fun φ hφ he hs hc hs2 => GppPairingDensityAssembly.density_annihilator_two_moments
      (D := D C) (measurable_D C) (polyBdd_D C) (L := L) (L'' := L / 2) (by positivity)
      (by linarith) (fun f hf hs h1 h0 => H f hf hs h1 h0) hφ he hs hc hs2
  -- Step 2: T = A m₁ + B m₂ on the even test functions on [−L/2, L/2]
  have hg1 : Continuous fun x : ℝ => Real.cosh (x / 2) := by fun_prop
  have hg2 : Continuous fun x : ℝ => x * Real.sinh (x / 2) := by fun_prop
  obtain ⟨A, B, hAB⟩ := exists_combination (Tform (L / 2) C) (pairWith (L / 2) _ hg1)
    (pairWith (L / 2) _ hg2) (fun φ h1 h2 => hann φ.1 φ.2.1 φ.2.2.1 φ.2.2.2 h1 h2)
  obtain ⟨B1, hB1, hb1⟩ := abs_pair_le (L / 2) hg1
  obtain ⟨B2, hB2, hb2⟩ := abs_pair_le (L / 2) hg2
  -- Step 3: the generating function and the blow-up estimate
  set f₀ : ℝ → ℝ := rho 1 one_pos with hf₀def
  have hf₀ : IsTestFunction f₀ := isTestFunction_rho 1 one_pos
  have hQ : 0 < ∫ u : ℝ, f₀ u ^ 2 := integral_rho_sq_pos
  set Q : ℝ := ∫ u : ℝ, f₀ u ^ 2 with hQdef
  obtain ⟨δ, m, K, hδ, hm, hblow⟩ := rhoBar_blowup hf₀ hQ
  set φ₀ : ℝ → ℝ := autocorr f₀ with hφ₀def
  have hφ₀ : IsTestFunction φ₀ := isTestFunction_autocorr hf₀
  have hφ₀e : ∀ x, φ₀ (-x) = φ₀ x := fun x => GppExplicitFormulaAssembly.autocorr_even f₀ x
  have hφ₀s : ∀ x : ℝ, 2 ≤ |x| → φ₀ x = 0 := fun x hx => autocorr_rho_eq_zero hx
  have hφ₀0 : φ₀ 0 = Q := autocorr_zero f₀
  set N₀ : ℝ := ∫ x : ℝ, |φ₀ x| with hN₀
  have hN₀0 : 0 ≤ N₀ := integral_nonneg fun x => abs_nonneg _
  set Mbd : ℝ := |A| * (B1 * N₀) + |B| * (B2 * N₀) with hMbd
  have hMbd0 : 0 ≤ Mbd := by positivity
  set R₀ : ℝ := (2 * Real.pi * Q * C + K + Mbd + 1) / m with hR₀
  set lam : ℝ := min (min 1 δ) (min (L / 4) (δ * Real.exp (-R₀) / 2)) with hlamdef
  have hlam : 0 < lam := lt_min (lt_min one_pos hδ) (lt_min (by positivity) (by positivity))
  have hlam1 : lam ≤ min 1 δ := min_le_left _ _
  have hlam2 : lam ≤ L / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlam3 : lam ≤ δ * Real.exp (-R₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the member of V
  have hmem : scaled φ₀ lam ∈ V (L / 2) := by
    refine ⟨isTestFunction_scaled hφ₀ hlam, fun x => ?_, fun x hx => ?_⟩
    · simp only [scaled, neg_div, hφ₀e]
    · have : 2 ≤ |x / lam| := by
        rw [abs_div, abs_of_pos hlam, le_div_iff₀ hlam]; linarith
      simp [scaled, hφ₀s _ this]
  set φl : V (L / 2) := ⟨scaled φ₀ lam, hmem⟩ with hφl
  -- boundedness of T φl
  have hint_abs : ∫ x : ℝ, |φl.1 x| = N₀ := integral_abs_scaled φ₀ hlam
  have hT_lower : -Mbd ≤ Tform (L / 2) C φl := by
    rw [hAB φl]
    have e1 := hb1 φl
    have e2 := hb2 φl
    rw [hint_abs] at e1 e2
    have a1 : |A * pairWith (L / 2) _ hg1 φl| ≤ |A| * (B1 * N₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
    have a2 : |B * pairWith (L / 2) _ hg2 φl| ≤ |B| * (B2 * N₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have := neg_abs_le (A * pairWith (L / 2) _ hg1 φl)
    have := neg_abs_le (B * pairWith (L / 2) _ hg2 φl)
    linarith
  -- evaluation of T φl
  have hline_l : ∀ t : ℝ, (hline φl.1 t).re = ‖hline f₀ (lam * t)‖ ^ 2 := fun t => by
    have : hline φl.1 t = hline φ₀ (lam * t) := hline_scaled hlam t
    rw [this, hφ₀def, hline_autocorr hf₀, Complex.ofReal_re]
  have hE : Integrable (fun u : ℝ => ‖hline f₀ u‖ ^ 2) := integrable_sq hf₀
  have hEl : Integrable (fun t : ℝ => ‖hline f₀ (lam * t)‖ ^ 2) :=
    hE.comp_mul_left' hlam.ne'
  have hDint : Integrable (fun t : ℝ => D C t * ‖hline f₀ (lam * t)‖ ^ 2) := by
    refine (integrable_D_re C φl.2.1).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hline_l t]
  have hρint : Integrable (fun t : ℝ => rhoBar t * ‖hline f₀ (lam * t)‖ ^ 2) := by
    refine ((hEl.const_mul C).sub hDint).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [D, Pi.sub_apply]; ring
  have hTeval : Tform (L / 2) C φl = C * (∫ t : ℝ, ‖hline f₀ (lam * t)‖ ^ 2) -
      ∫ t : ℝ, rhoBar t * ‖hline f₀ (lam * t)‖ ^ 2 := by
    have e1 : Tform (L / 2) C φl = ∫ t : ℝ, D C t * (hline φl.1 t).re := rfl
    have e2 : ∫ t : ℝ, D C t * (hline φl.1 t).re =
        ∫ t : ℝ, (C * ‖hline f₀ (lam * t)‖ ^ 2 - rhoBar t * ‖hline f₀ (lam * t)‖ ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [hline_l t, D]; ring
    have e3 := integral_sub (hEl.const_mul C) hρint
    rw [e1, e2, e3, integral_const_mul]
  have hscale : ∫ t : ℝ, ‖hline f₀ (lam * t)‖ ^ 2 = lam⁻¹ * (2 * Real.pi * Q) := by
    have := Measure.integral_comp_mul_left (fun u : ℝ => ‖hline f₀ u‖ ^ 2) lam
    rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul, integral_E hf₀] at this
    exact this
  have hI := hblow lam hlam hlam1
  -- the contradiction
  have hup : Tform (L / 2) C φl ≤ lam⁻¹ * (2 * Real.pi * Q * C - m * Real.log (δ / lam) + K) := by
    have hI' : lam⁻¹ * (m * Real.log (δ / lam) - K) ≤
        ∫ t : ℝ, rhoBar t * ‖hline f₀ (lam * t)‖ ^ 2 := hI
    have h1 := hTeval
    have h2 := hscale
    rw [h2] at h1
    have h3 : lam⁻¹ * (2 * Real.pi * Q * C - m * Real.log (δ / lam) + K) =
        C * (lam⁻¹ * (2 * Real.pi * Q)) - lam⁻¹ * (m * Real.log (δ / lam) - K) := by ring
    rw [h1, h3]
    linarith
  have hlog : R₀ < Real.log (δ / lam) := by
    have hlt : Real.exp R₀ < δ / lam := by
      rw [lt_div_iff₀ hlam]
      have h3 : lam * Real.exp R₀ ≤ δ * Real.exp (-R₀) / 2 * Real.exp R₀ :=
        mul_le_mul_of_nonneg_right hlam3 (Real.exp_pos _).le
      have h4 : Real.exp (-R₀) * Real.exp R₀ = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos R₀, Real.exp_pos (-R₀)]
    calc R₀ = Real.log (Real.exp R₀) := (Real.log_exp R₀).symm
      _ < Real.log (δ / lam) := Real.log_lt_log (Real.exp_pos _) hlt
  have hmR : m * R₀ = 2 * Real.pi * Q * C + K + Mbd + 1 := by
    rw [hR₀]; field_simp
  have hlam_le1 : lam ≤ 1 := hlam1.trans (min_le_left _ _)
  have hfin : -Mbd ≤ lam⁻¹ * (2 * Real.pi * Q * C - m * Real.log (δ / lam) + K) :=
    hT_lower.trans hup
  have h5 : -Mbd * lam ≤ 2 * Real.pi * Q * C - m * Real.log (δ / lam) + K := by
    have := mul_le_mul_of_nonneg_left hfin hlam.le
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    linarith
  nlinarith [mul_lt_mul_of_pos_left hlog hm, mul_le_mul_of_nonneg_left hlam_le1 hMbd0]

end GppEcorrNoConstant

#print axioms GppEcorrNoConstant.exists_combination
#print axioms GppEcorrNoConstant.abs_pair_le
#print axioms GppEcorrNoConstant.hline_scaled
#print axioms GppEcorrNoConstant.integral_rho_sq_pos
#print axioms GppEcorrNoConstant.no_constant_celestial_weight
