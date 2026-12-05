/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ExplicitFormulaWindow
import GppVerify.RiemannHypothesis.ArchimedeanFrequencySplit
import GppVerify.RiemannHypothesis.AutocorrTransport
import GppVerify.RiemannHypothesis.KineticSymbolLogBound
import GppVerify.CelestialHolography.PSSPacketPlancherelOne

/-!
# The packet pairing and the Weil pairing in one frequency form, on the pole-killed window core

Take a real test function `f` supported in `|y| ≤ L/2` with `L < log 2` (the window core), write
`h_f(r) = f̂(1/2 + i r)` for its critical-line transform, and let `ρ̄(r) = Re ψ(1/4 + i r/2) − log π`.

**Arithmetic side (the tree's Weil form).**
* `zeroSum_autocorr_eq`: the zero sum of `autocorr f` is `poleTerm (autocorr f) + (1/2π) ∫ ‖h_f‖² ρ̄`.
* `poleTerm_autocorr`: `poleTerm (autocorr f) = 2 f̂(1) f̂(0)` in the spectral-transform
  normalisation; `PoleKilled f` (both exponential moments vanish, Touchstone's `Ψ_f(0) = Ψ_f(1) = 0`)
  gives `poleTerm_autocorr_eq_zero` and `zeroSum_autocorr_eq_poleKilled`: the zero sum is
  `(1/2π) ∫ ‖h_f‖² ρ̄`.

**Celestial side (the `d = 1` packet pairing, `pssPacketPlancherel_one`).**
* `radialAmp f ω = ω^(-1/2) f(log ω)` is the radial profile of `f` (`ω = e^y`); it is smooth with
  compact support in `(0, ∞)` (`contDiff_radialAmp`, `support_radialAmp_subset`) and has the norm of
  `f`: `integral_radialAmp_sq`.
* `packetPairing_radial`: the Klein–Gordon pairing of the packet with profile `radialAmp f ⊗ χ` is
  `(2π)² (∫ f²) (∫ |χ|²)`; `packetPairing_frequency` writes it as `(1/2π) ∫ (2π)² c_χ ‖h_f‖² dr`.

**The common form.** `common_form`: on the pole-killed window core both pairings are
`(1/2π) ∫ w(r) ‖h_f(r)‖² dr`, the celestial weight is the constant `w_C = (2π)² c_χ`, the arithmetic
weight is `w_A = ρ̄`. The two weights differ: `ρ̄(0) < 0 < ρ̄(20)` (`rhoBar_zero_neg`,
`rhoBar_twenty_pos`, `rhoBar_changes_sign`, `rhoBar_not_const`), so no constant multiple relates them.

Assembled from `window_formula_autocorr`, `archimedeanTerm_autocorr_eq`, `integral_sq`,
`spectralTransform_autocorr`, `digamma_quarter_re`, `re_digamma_zq_ge` and the packet Plancherel
identity.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppArchimedeanId GppAutocorrTransport
  GppArchimedeanFrequencySplit GppArithmeticReflection GppWeilCriterion GppXiZeroCounting
  GppLogDerivZeroFree

namespace GppPacketPairing

/-- The archimedean density `ρ̄(r) = Re ψ(1/4 + i r/2) − log π`. -/
noncomputable def rhoBar (r : ℝ) : ℝ := (Complex.digamma (zq r)).re - Real.log Real.pi

/-- **The pole of an autocorrelation.** `poleTerm (autocorr f) = 2 f̂(1) f̂(0)`. -/
theorem poleTerm_autocorr {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ((poleTerm (autocorr f) : ℝ) : ℂ) = 2 * (spectralTransform f 1 * spectralTransform f 0) := by
  have hg := isTestFunction_autocorr hf
  have h1 := spectralTransform_autocorr hf 1
  have h0 := spectralTransform_autocorr hf 0
  have hint : ∀ c : ℂ, Integrable (fun u : ℝ => (autocorr f u : ℂ) * Complex.exp (c * u)) := by
    intro c
    have hc : Continuous (fun u : ℝ => (autocorr f u : ℂ) * Complex.exp (c * u)) :=
      (Complex.continuous_ofReal.comp hg.1.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine hc.integrable_of_hasCompactSupport ?_
    exact (hg.2.comp_left Complex.ofReal_zero).mul_right
  have key : ((poleTerm (autocorr f) : ℝ) : ℂ) =
      spectralTransform (autocorr f) 1 + spectralTransform (autocorr f) 0 := by
    unfold poleTerm spectralTransform
    rw [← integral_add (hint _) (hint _), ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [Real.cosh_eq]
    push_cast
    ring_nf
  rw [key, h1, h0]
  norm_num
  ring

/-- **The pole-killed class** (Touchstone's moment conditions `Ψ_f(0) = Ψ_f(1) = 0`):
both exponential moments of `f` vanish. -/
def PoleKilled (f : ℝ → ℝ) : Prop := spectralTransform f 1 = 0 ∧ spectralTransform f 0 = 0

/-- On the pole-killed class the pole term of the autocorrelation vanishes. -/
theorem poleTerm_autocorr_eq_zero {f : ℝ → ℝ} (hf : IsTestFunction f) (hk : PoleKilled f) :
    poleTerm (autocorr f) = 0 := by
  have h := poleTerm_autocorr hf
  rw [hk.1, zero_mul, mul_zero] at h
  exact_mod_cast h

/-- **The arithmetic pairing on the window core, in frequency form.** For a real test function `f`
supported in `|y| ≤ L/2` with `L < log 2`, the zero sum of the autocorrelation is the pole plus
`(1/2π) ∫ ‖h_f(r)‖² ρ̄(r) dr`. -/
theorem zeroSum_autocorr_eq {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ =
      ((poleTerm (autocorr f) +
        (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline f r‖ ^ 2 * rhoBar r : ℝ) : ℂ) := by
  rw [GppExplicitFormulaWindow.window_formula_autocorr hf hsupp hL,
    archimedeanTerm_autocorr_eq hf]
  rfl

/-- On the pole-killed window core the zero sum of the autocorrelation is
`(1/2π) ∫ ‖h_f(r)‖² ρ̄(r) dr`, with no pole term. -/
theorem zeroSum_autocorr_eq_poleKilled {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) (hk : PoleKilled f) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ =
      (((1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline f r‖ ^ 2 * rhoBar r : ℝ) : ℂ) := by
  rw [zeroSum_autocorr_eq hf hsupp hL, poleTerm_autocorr_eq_zero hf hk, zero_add]

/-- **`ρ̄(0) = −γ − π/2 − 3 log 2 − log π`.** -/
theorem rhoBar_zero :
    rhoBar 0 = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi := by
  unfold rhoBar
  have : zq 0 = (((1 / 4 : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp [zq]
  rw [this, GppKinetic.digamma_quarter_re]

/-- **The archimedean density is negative at `r = 0`.** `ρ̄(0) < 0` (numerically `−5.372…`). -/
theorem rhoBar_zero_neg : rhoBar 0 < 0 := by
  rw [rhoBar_zero]
  have h1 : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have h2 : 0 < Real.pi / 2 := by positivity
  have h3 : 0 < 3 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have h4 : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  linarith

/-- **`ρ̄(20) > 0`** (numerically `ρ̄(20) ≈ 1.1`), from the digamma floor
`ρ̄(r) ≥ log(|r|/2π) − 1/|r|` for `|r| ≥ 2`. -/
theorem rhoBar_twenty_pos : 0 < rhoBar 20 := by
  have h := re_digamma_zq_ge (r := 20) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h
  unfold rhoBar
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : 1 < Real.log (20 / (2 * Real.pi)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    rw [lt_div_iff₀ hπ]
    nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9]
  linarith

/-- **The archimedean density changes sign.** `ρ̄(0) < 0 < ρ̄(20)`: the weight of the arithmetic
pairing in the common form is not a constant multiple of the constant celestial weight. -/
theorem rhoBar_changes_sign : ∃ r₁ r₂ : ℝ, rhoBar r₁ < 0 ∧ 0 < rhoBar r₂ :=
  ⟨0, 20, rhoBar_zero_neg, rhoBar_twenty_pos⟩

theorem rhoBar_not_const : ¬ ∃ κ : ℝ, ∀ r : ℝ, rhoBar r = κ := by
  rintro ⟨κ, hκ⟩
  have h0 := rhoBar_zero_neg
  have h1 := rhoBar_twenty_pos
  rw [hκ 0] at h0
  rw [hκ 20] at h1
  linarith

/-! ### The celestial side: the radial amplitude of a log-variable function -/

/-- The radial amplitude `α(ω) = ω^(-1/2) f(log ω)` for `ω > 0` (and `0` otherwise): the celestial
radial profile of the log-variable function `f`, `ω = e^y`. -/
noncomputable def radialAmp (f : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if 0 < ω then ω ^ (-(1 / 2 : ℝ)) * f (Real.log ω) else 0

theorem radialAmp_eq_zero_of_lt {f : ℝ → ℝ} {R : ℝ} (hsupp : ∀ y : ℝ, R < |y| → f y = 0)
    {ω : ℝ} (hω : ω < Real.exp (-R)) : radialAmp f ω = 0 := by
  unfold radialAmp
  split_ifs with h
  · have hlog : Real.log ω < -R := by
      rw [Real.log_lt_iff_lt_exp h]; exact hω
    have : R < |Real.log ω| := by
      have := neg_abs_le (Real.log ω)
      linarith
    rw [hsupp _ this, mul_zero]
  · rfl

theorem radialAmp_eq_zero_of_gt {f : ℝ → ℝ} {R : ℝ} (hsupp : ∀ y : ℝ, R < |y| → f y = 0)
    {ω : ℝ} (hω : Real.exp R < ω) : radialAmp f ω = 0 := by
  unfold radialAmp
  have h : 0 < ω := lt_trans (Real.exp_pos R) hω
  rw [if_pos h]
  have hlog : R < Real.log ω := by
    rw [Real.lt_log_iff_exp_lt h]; exact hω
  have : R < |Real.log ω| := lt_of_lt_of_le hlog (le_abs_self _)
  rw [hsupp _ this, mul_zero]

theorem contDiff_radialAmp {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {R : ℝ}
    (hsupp : ∀ y : ℝ, R < |y| → f y = 0) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialAmp f) := by
  rw [contDiff_iff_contDiffAt]
  intro ω
  by_cases hω : 0 < ω
  · have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log ω := Real.contDiffAt_log.mpr hω.ne'
    have hpow : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) ω :=
      Real.contDiffAt_rpow_const_of_ne hω.ne'
    have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * f (Real.log x)) ω :=
      hpow.mul ((hf.contDiffAt).comp ω hlog)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hω] with x hx
    simp [radialAmp, mem_Ioi.mp hx]
  · have hlt : ω < Real.exp (-R) := by
      have : ω ≤ 0 := not_lt.mp hω
      exact lt_of_le_of_lt this (Real.exp_pos _)
    have h0 : radialAmp f =ᶠ[nhds ω] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact radialAmp_eq_zero_of_lt hsupp hx
    exact (contDiffAt_const).congr_of_eventuallyEq h0

theorem support_radialAmp_subset {f : ℝ → ℝ} {R : ℝ} (hsupp : ∀ y : ℝ, R < |y| → f y = 0) :
    Function.support (radialAmp f) ⊆ Icc (Real.exp (-R)) (Real.exp R) := by
  intro ω hω
  by_contra hnot
  simp only [mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · exact hω (radialAmp_eq_zero_of_lt hsupp h)
  · exact hω (radialAmp_eq_zero_of_gt hsupp h)

theorem radialAmp_exp (f : ℝ → ℝ) (u : ℝ) :
    radialAmp f (Real.exp u) = Real.exp (-u / 2) * f u := by
  unfold radialAmp
  rw [if_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_mul]
  congr 2
  ring

/-- **The log substitution is an isometry.** `∫_{ω>0} α(ω)² dω = ∫ f(y)² dy`: the radial amplitude of
`f` has the same `L²(dω)` norm as `f` has in `L²(dy)`. -/
theorem integral_radialAmp_sq (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), (radialAmp f x) ^ 2 = ∫ u : ℝ, (f u) ^ 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun x : ℝ => (radialAmp f x) ^ 2)
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, radialAmp_exp, abs_of_pos (Real.exp_pos u)]
  rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  have : (u + ((2 : ℕ) : ℝ) * (-u / 2)) = 0 := by push_cast; ring
  rw [this, Real.exp_zero, one_mul]

/-- `autocorr f 0 = ∫ f²`. -/
theorem autocorr_zero (f : ℝ → ℝ) : autocorr f 0 = ∫ u : ℝ, (f u) ^ 2 := by
  unfold autocorr
  simp [sq]

/-- **The celestial packet pairing of a radial state, in terms of the log-variable function.**
The Klein–Gordon pairing of the plane-wave packet with profile `F(ω, w) = α(ω) χ(w)`, where
`α = radialAmp f` is the radial amplitude of the log-variable function `f` and `χ` is a smooth
compactly supported profile on the celestial line, is
`(2π)² · ∫ f² · ∫ |χ|²`. -/
theorem packetPairing_radial {f : ℝ → ℝ} (hf : IsTestFunction f) {R : ℝ}
    (hsupp : ∀ y : ℝ, R < |y| → f y = 0)
    {χ : (Fin 1 → ℝ) → ℂ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (t : ℝ) :
    GppKleinGordonPairing.kgPairing t
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w)
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w) =
      (((2 * Real.pi) ^ 2 * autocorr f 0 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w) := by
  have hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialAmp f) := contDiff_radialAmp hf.1 hsupp
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (x : ℝ) (w : Fin 1 → ℝ) => ((radialAmp f x : ℝ) : ℂ) * χ w) :=
    ((Complex.ofRealCLM.contDiff.comp (hα.comp contDiff_fst))).mul (hχs.comp contDiff_snd)
  set K : Set (ℝ × (Fin 1 → ℝ)) :=
    Icc (Real.exp (-R)) (Real.exp R) ×ˢ tsupport χ with hK
  have hKc : IsCompact K := isCompact_Icc.prod hχc
  have hsub : tsupport (Function.uncurry fun (x : ℝ) (w : Fin 1 → ℝ) =>
      ((radialAmp f x : ℝ) : ℂ) * χ w) ⊆ K := by
    refine closure_minimal ?_ hKc.isClosed
    intro p hp
    have h1 : radialAmp f p.1 ≠ 0 := by
      intro h
      apply hp
      simp [Function.uncurry, h]
    have h2 : χ p.2 ≠ 0 := by
      intro h
      apply hp
      simp [Function.uncurry, h]
    exact ⟨support_radialAmp_subset hsupp h1, subset_tsupport _ h2⟩
  have hc : HasCompactSupport (Function.uncurry fun (x : ℝ) (w : Fin 1 → ℝ) =>
      ((radialAmp f x : ℝ) : ℂ) * χ w) :=
    hKc.of_isClosed_subset (isClosed_tsupport _) hsub
  have ht : tsupport (Function.uncurry fun (x : ℝ) (w : Fin 1 → ℝ) =>
      ((radialAmp f x : ℝ) : ℂ) * χ w) ⊆ Ioi 0 ×ˢ univ := by
    intro p hp
    have := hsub hp
    exact ⟨lt_of_lt_of_le (Real.exp_pos _) this.1.1, mem_univ _⟩
  have h := GppPSSPacket.pssPacketPlancherel_one _ _ hs hs hc hc ht ht t
  rw [h]
  have hin : ∀ x : ℝ, ∫ w : Fin 1 → ℝ, ((x : ℂ) ^ (1 - ((1 : ℕ) : ℂ))) *
      ((((radialAmp f x : ℝ) : ℂ) * χ w) * (starRingEnd ℂ) (((radialAmp f x : ℝ) : ℂ) * χ w)) =
        (((radialAmp f x) ^ 2 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w) := by
    intro x
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Nat.cast_one, sub_self, Complex.cpow_zero, one_mul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_radialAmp_sq, autocorr_zero]
  push_cast
  ring

/-- **The celestial packet pairing in frequency form.** With `c_χ = ∫ |χ|²`,
the pairing of the radial state of `f` is `(1/2π) ∫ (2π)² c_χ ‖h_f(r)‖² dr`: a constant density
`(2π)² c_χ` against `‖h_f‖²`. -/
theorem packetPairing_frequency {f : ℝ → ℝ} (hf : IsTestFunction f) {R : ℝ}
    (hsupp : ∀ y : ℝ, R < |y| → f y = 0)
    {χ : (Fin 1 → ℝ) → ℂ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (t : ℝ) :
    GppKleinGordonPairing.kgPairing t
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w)
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ r : ℝ, ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w)) *
          ((‖hline f r‖ ^ 2 : ℝ) : ℂ) := by
  rw [packetPairing_radial hf hsupp hχs hχc t]
  have hint : ∫ r : ℝ, ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w)) *
      ((‖hline f r‖ ^ 2 : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w)) *
        ((∫ r : ℝ, ‖hline f r‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal]
  rw [hint, integral_sq hf]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Both pairings in the common form `(1/2π) ∫ w(r) ‖h_f(r)‖² dr`** on the pole-killed window core.
The celestial packet pairing has the constant weight `w_C = (2π)² c_χ`; the arithmetic pairing (the
zero sum of the autocorrelation) has the weight `w_A = ρ̄`. -/
theorem common_form {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) (hk : PoleKilled f)
    {χ : (Fin 1 → ℝ) → ℂ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (t : ℝ) :
    (GppKleinGordonPairing.kgPairing t
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w)
        (GppPSSRadialPairing.wavePacket fun x w => ((radialAmp f x : ℝ) : ℂ) * χ w) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ r : ℝ, ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ w, χ w * (starRingEnd ℂ) (χ w)) *
          ((‖hline f r‖ ^ 2 : ℝ) : ℂ)) ∧
    (∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) * ∫ r : ℝ, (rhoBar r : ℂ) * ((‖hline f r‖ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨packetPairing_frequency hf (R := L / 2) hsupp hχs hχc t, ?_⟩
  rw [zeroSum_autocorr_eq_poleKilled hf hsupp hL hk]
  have hI : ∫ r : ℝ, (rhoBar r : ℂ) * ((‖hline f r‖ ^ 2 : ℝ) : ℂ) =
      ((∫ r : ℝ, ‖hline f r‖ ^ 2 * rhoBar r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only
    push_cast
    ring
  rw [hI]
  push_cast
  ring

end GppPacketPairing

#print axioms GppPacketPairing.poleTerm_autocorr
#print axioms GppPacketPairing.zeroSum_autocorr_eq
#print axioms GppPacketPairing.rhoBar_zero_neg
#print axioms GppPacketPairing.integral_radialAmp_sq
#print axioms GppPacketPairing.packetPairing_radial
#print axioms GppPacketPairing.common_form
#print axioms GppPacketPairing.rhoBar_not_const
