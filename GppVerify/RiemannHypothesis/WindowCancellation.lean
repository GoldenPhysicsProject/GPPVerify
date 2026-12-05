/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PacketPairingWeilForm
import GppVerify.RiemannHypothesis.KineticSymbolLogBound
import GppVerify.RiemannHypothesis.XiLineBounds
import GppVerify.RiemannHypothesis.ContourLimit
import GppVerify.RiemannHypothesis.ExplicitFormulaWindow

/-!
# The negative archimedean part cannot be cancelled on the pole-killed window class

Let `ρ̄(r) = Re ψ(1/4 + ir/2) − log π` (`GppPacketPairing.rhoBar`). It is even, continuous and
nondecreasing on `[0, ∞)` (`rhoBar_eq_kinetic`: `ρ̄(r) = a(r) + ρ̄(0)` with the kinetic symbol `a`
monotone), with `ρ̄(0) < 0 < ρ̄(20)`. So `t₀ := sup {t ≥ 0 : ρ̄(t) < 0}` is a positive cut
(`t0_pos`) with `ρ̄ < 0` on `|t| < t₀` and `ρ̄ ≥ 0` on `|t| ≥ t₀` (`rhoBar_neg_of_lt`,
`rhoBar_nonneg_of_ge`). Numerically `t₀ = 6.2898…`.

For a real test function `f` the frequency form of the archimedean term of `autocorr f` splits at
`t₀`: `(1/2π) ∫ ‖f̂‖² ρ̄ = archNeg f + archFar f` (`archNeg_add_archFar`), with
`archFar f ≥ 0` (`archFar_nonneg`) and `archNeg f ≤ 0` (`archNeg_nonpos`).

* `archNeg_neg`: `archNeg f < 0` for every test function `f ≠ 0`. The integrand is continuous and
  nonpositive on `(−t₀, t₀)`; if the integral vanished then `f̂(½ + it) = 0` for all `|t| < t₀`
  (`eq_zero_of_hline_eq_zero`), `spectralTransform f` is entire, hence zero, and Fourier inversion
  gives `f = 0`.
* `cancellation_obstruction`: on the pole-killed window class (`PoleKilled f`, `f` supported in
  `|y| ≤ L/2`, `L < log 2`, `f ≠ 0`) the pole term of `autocorr f` is `0`, so the zero sum
  `Σ_ρ m_ρ ĝ(ρ) = archNeg f + archFar f` has a strictly negative part that the pole term does not
  supply, and `archFar f` carries all of the positivity (`archFar_gt_of_zeroSum_nonneg`).

This is the exact, unconditional content behind the window-class cancellation reading: on the
pole-killed class the negative part `archNeg` is strictly negative for every nonzero `f`. The
numerical crossing radius of the Gaussian bump family is a statement about particular numbers and
is not part of this module.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppArithmeticReflection GppPacketPairing GppWeilCriterion
  GppXiZeroCounting GppLogDerivZeroFree

namespace GppWindowCancellation

theorem rhoBar_eq_kinetic (t : ℝ) : rhoBar t = GppKinetic.kineticSymbol t + rhoBar 0 := by
  have h0 : zq 0 = (((1 / 4 : ℝ)) : ℂ) := by apply Complex.ext <;> simp [zq]
  unfold rhoBar GppKinetic.kineticSymbol
  rw [h0, zq_eq]
  ring

theorem rhoBar_monotoneOn : MonotoneOn rhoBar (Ici 0) := by
  intro x hx y hy hxy
  rw [rhoBar_eq_kinetic x, rhoBar_eq_kinetic y]
  have := GppKinetic.kineticSymbol_monotoneOn hx hy hxy
  linarith

theorem rhoBar_neg (t : ℝ) : rhoBar (-t) = rhoBar t := by
  unfold rhoBar
  congr 1
  have hc : zq (-t) = (starRingEnd ℂ) (zq t) := by
    rw [zq_eq, zq_eq]
    apply Complex.ext <;> simp [neg_div]
  have hnp : ∀ m : ℕ, zq t ≠ -m := zq_not_pole t
  rw [hc, GppDigammaQuarterSech.digamma_conj hnp, Complex.conj_re]

theorem continuous_rhoBar : Continuous rhoBar := by
  unfold rhoBar
  refine Continuous.sub ?_ continuous_const
  refine Complex.continuous_re.comp ?_
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hz : Continuous zq := by unfold zq; fun_prop
  exact (GppXiLineBounds.continuousAt_digamma (by simp [zq_re])).comp hz.continuousAt

/-! ### The cut `t₀`: `ρ̄ < 0` inside, `ρ̄ ≥ 0` outside -/

/-- The set of `t ≥ 0` where `ρ̄ < 0`. -/
def negSet : Set ℝ := {t | 0 ≤ t ∧ rhoBar t < 0}

/-- **The cut** `t₀ = sup {t ≥ 0 : ρ̄(t) < 0}` (numerically `t₀ = 6.2898…`). -/
noncomputable def t0 : ℝ := sSup negSet

theorem negSet_nonempty : negSet.Nonempty := ⟨0, le_rfl, rhoBar_zero_neg⟩

theorem negSet_bddAbove : BddAbove negSet := by
  refine ⟨20, fun t ht => ?_⟩
  by_contra h
  have h20 : (20 : ℝ) ≤ t := (not_le.mp h).le
  have := rhoBar_monotoneOn (show (20 : ℝ) ∈ Ici 0 by norm_num) (show t ∈ Ici 0 from ht.1) h20
  have := rhoBar_twenty_pos
  linarith [ht.2]

theorem t0_pos : 0 < t0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), rhoBar t < 0 :=
    continuous_rhoBar.continuousAt.eventually_lt continuousAt_const rhoBar_zero_neg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : δ / 2 ∈ negSet := by
    refine ⟨by positivity, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  exact lt_of_lt_of_le (by positivity) (le_csSup negSet_bddAbove hmem)

theorem rhoBar_neg_of_lt {t : ℝ} (ht : |t| < t0) : rhoBar t < 0 := by
  have h0 : rhoBar |t| < 0 := by
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup negSet_nonempty ht
    have := rhoBar_monotoneOn (show |t| ∈ Ici 0 from abs_nonneg t) (show s ∈ Ici 0 from hs.1) hts.le
    linarith [hs.2]
  rcases abs_choice t with h | h
  · rwa [h] at h0
  · rw [h, rhoBar_neg] at h0; exact h0

theorem rhoBar_nonneg_of_ge {t : ℝ} (ht : t0 ≤ |t|) : 0 ≤ rhoBar t := by
  have h0 : 0 ≤ rhoBar |t| := by
    by_contra hneg
    have hlt : rhoBar |t| < 0 := not_le.mp hneg
    have hev : ∀ᶠ s in 𝓝 |t|, rhoBar s < 0 :=
      continuous_rhoBar.continuousAt.eventually_lt continuousAt_const hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : |t| + δ / 2 ∈ negSet := by
      refine ⟨by positivity, hball ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have h1 : |t| + δ / 2 ≤ t0 := le_csSup negSet_bddAbove hmem
    linarith
  rcases abs_choice t with h | h
  · rwa [h] at h0
  · rw [h, rhoBar_neg] at h0; exact h0

/-! ### The negative and far parts of the archimedean integral -/

theorem integrable_sq_rhoBar {f : ℝ → ℝ} (hf : IsTestFunction f) :
    Integrable (fun t : ℝ => ‖hline f t‖ ^ 2 * rhoBar t) := by
  have h := (integrable_sq_mul_re hf).sub ((integrable_sq hf).const_mul (Real.log Real.pi))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [rhoBar, Pi.sub_apply]
  ring

/-- The part of `(1/2π) ∫ ‖f̂‖² ρ̄` on `|t| < t₀`, where `ρ̄ < 0`. -/
noncomputable def archNeg (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in Ioo (-t0) t0, ‖hline f t‖ ^ 2 * rhoBar t

/-- The part on `|t| ≥ t₀`, where `ρ̄ ≥ 0`. -/
noncomputable def archFar (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (Ioo (-t0) t0)ᶜ, ‖hline f t‖ ^ 2 * rhoBar t

theorem archNeg_add_archFar {f : ℝ → ℝ} (hf : IsTestFunction f) :
    archNeg f + archFar f = (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖hline f t‖ ^ 2 * rhoBar t := by
  unfold archNeg archFar
  rw [← mul_add, integral_add_compl measurableSet_Ioo (integrable_sq_rhoBar hf)]

theorem mem_Ioo_of_abs_lt {t : ℝ} (h : |t| < t0) : t ∈ Ioo (-t0) t0 := abs_lt.1 h |> fun h => ⟨h.1, h.2⟩

theorem abs_ge_of_not_mem {t : ℝ} (h : t ∉ Ioo (-t0) t0) : t0 ≤ |t| := by
  by_contra hlt
  exact h (mem_Ioo_of_abs_lt (not_le.mp hlt))

theorem archFar_nonneg (f : ℝ → ℝ) : 0 ≤ archFar f := by
  unfold archFar
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo.compl fun t ht => ?_)
  exact mul_nonneg (by positivity) (rhoBar_nonneg_of_ge (abs_ge_of_not_mem ht))

theorem archNeg_nonpos (f : ℝ → ℝ) : archNeg f ≤ 0 := by
  unfold archNeg
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (setIntegral_nonpos measurableSet_Ioo fun t ht => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (rhoBar_neg_of_lt (abs_lt.2 ⟨ht.1, ht.2⟩)).le

/-- **A nonzero test function has `f̂ ≢ 0` on the cut interval.** If `f̂(½ + it) = 0` for all
`|t| < t₀` then `f = 0`: `spectralTransform f` is entire, so it vanishes identically, and the
Fourier inversion formula returns `f = 0`. -/
theorem eq_zero_of_hline_eq_zero {f : ℝ → ℝ} (hf : IsTestFunction f)
    (h : ∀ t : ℝ, |t| < t0 → hline f t = 0) (v : ℝ) : f v = 0 := by
  have hF : Differentiable ℂ (spectralTransform f) :=
    GppContourLimit.differentiable_spectralTransform hf
  have han : AnalyticOnNhd ℂ (spectralTransform f) Set.univ := fun z _ => hF.analyticAt z
  set γ : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hγ
  have hγc : Continuous γ := by simp only [hγ]; fun_prop
  have hγ0 : γ 0 = 1 / 2 := by simp [hγ]
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hγc.tendsto 0
      rw [hγ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq
      have := congrArg Complex.im (hγ0 ▸ heq : γ t = 1 / 2)
      simp [hγ] at this
      exact (ne_of_gt ht) this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), spectralTransform f (γ t) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT t0_pos] with t ht
    exact h t (by rw [abs_of_pos ht.1]; exact ht.2)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), spectralTransform f z = 0 :=
    htend.frequently hev.frequently
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (1 / 2 : ℂ)) hfreq
  have hall : ∀ r : ℝ, hline f r = 0 := fun r => hzero (Set.mem_univ _)
  have hinv := inversion hf v
  simp only [hall, mul_zero, integral_zero] at hinv
  exact_mod_cast (by simpa using hinv : (f v : ℂ) = 0)

theorem archNeg_neg {f : ℝ → ℝ} (hf : IsTestFunction f) (hne : ∃ y, f y ≠ 0) : archNeg f < 0 := by
  by_contra hnot
  have h0 : archNeg f = 0 := le_antisymm (archNeg_nonpos f) (not_lt.1 hnot)
  unfold archNeg at h0
  have hI : ∫ t in Ioo (-t0) t0, ‖hline f t‖ ^ 2 * rhoBar t = 0 := by
    have hpos : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h0).resolve_left hpos
  set G : ℝ → ℝ := fun t => ‖hline f t‖ ^ 2 * rhoBar t with hG
  have hGc : Continuous G := ((hline_continuous hf).norm.pow 2).mul continuous_rhoBar
  have hint : IntegrableOn (fun t => -G t) (Ioo (-t0) t0) :=
    ((integrable_sq_rhoBar hf).neg).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-t0) t0)] fun t => -G t := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have : G t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (rhoBar_neg_of_lt (abs_lt.2 ⟨ht.1, ht.2⟩)).le
    simpa using this
  have hz : ∫ t in Ioo (-t0) t0, -G t = 0 := by rw [integral_neg, hI, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hz
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hGc.neg.continuousOn continuousOn_const
  have hh : ∀ t : ℝ, |t| < t0 → hline f t = 0 := by
    intro t ht
    have h1 : -G t = 0 := heq (mem_Ioo_of_abs_lt ht)
    have h2 : ‖hline f t‖ ^ 2 * rhoBar t = 0 := by simpa [hG] using h1
    have h3 : ‖hline f t‖ ^ 2 = 0 :=
      (mul_eq_zero.1 h2).resolve_right (rhoBar_neg_of_lt ht).ne
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
  obtain ⟨y, hy⟩ := hne
  exact hy (eq_zero_of_hline_eq_zero hf hh y)

/-- **The pole-killed window class: the zero sum splits into a strictly negative part and a
nonnegative far part, and the pole is `0`.** -/
theorem cancellation_obstruction {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) (hk : PoleKilled f)
    (hne : ∃ y, f y ≠ 0) :
    poleTerm (autocorr f) = 0 ∧ archNeg f < 0 ∧ 0 ≤ archFar f ∧
      ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f) ρ =
        ((archNeg f + archFar f : ℝ) : ℂ) := by
  refine ⟨poleTerm_autocorr_eq_zero hf hk, archNeg_neg hf hne, archFar_nonneg f, ?_⟩
  rw [zeroSum_autocorr_eq_poleKilled hf hsupp hL hk, archNeg_add_archFar hf]

/-- If the zero sum is nonnegative on a nonzero pole-killed window function, the far part is
strictly positive and at least `|archNeg|`. -/
theorem archFar_gt_of_zeroSum_nonneg {f : ℝ → ℝ} (hf : IsTestFunction f) (hne : ∃ y, f y ≠ 0)
    (hS : 0 ≤ archNeg f + archFar f) : 0 < archFar f ∧ -archNeg f ≤ archFar f := by
  have h := archNeg_neg hf hne
  constructor <;> linarith

end GppWindowCancellation

#print axioms GppWindowCancellation.t0_pos
#print axioms GppWindowCancellation.archNeg_neg
#print axioms GppWindowCancellation.cancellation_obstruction
#print axioms GppWindowCancellation.archFar_gt_of_zeroSum_nonneg
