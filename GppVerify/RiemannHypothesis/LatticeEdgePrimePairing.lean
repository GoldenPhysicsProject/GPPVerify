/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ArchimedeanIdentification
import GppVerify.RiemannHypothesis.LatticeShadowPrimeDelay
import GppVerify.RiemannHypothesis.EdgeLineFold
import GppVerify.RiemannHypothesis.WeilSupportLadder

/-!
# The lattice edge, prime half

The lattice time delay at `Re Δ = 1 + σ` is `lamLog(1 + σ + iτ) + lamLog(1 + σ − iτ)`. On `Re s > 1`
`lamLog = g_∞ − Σ Λ(n) n^{−s}` (`lamLog_eq_sub_lseries`). This module pairs the Dirichlet series with
the Fourier transform `ĝ` of a test function `g` and identifies the limit `σ → 0⁺` with the edge
prime sum.

* `lamLog_split_ge`: `Λ'/Λ = g_∞ + ζ'/ζ` on `Re s ≥ 1`, `s ≠ 1` (the in-tree `lamLog_split` is the
  case `Re s = 1`; the proof is identical).
* `lamLog_eq_sub_lseries`: on `Re s > 1`, `Λ'/Λ(s) = g_∞(s) − L(Λ, s)`
  (`ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`).
* `aN σ n = Λ(n) n^{−(1+σ)}`; `lseries_term_eq`: the `n`-th term of `L(Λ, 1 + σ + i sg τ)` is
  `aN σ n · e^{−iτ (sg log n)}`.
* `prime_pairing` (`σ > 0`): `∫ ĝ(τ) · (−L(Λ, 1 + σ + i sg τ)) dτ = −2π Σ aN σ n · g(sg log n)`, by
  Fourier inversion termwise (`integral_hline_phase`) and `integral_tsum_of_summable_integral_norm`.
* `integrable_hline_mul_lseries`: the integrand is integrable (continuous bounded times integrable),
  so the two signs `sg = ±1` can be added inside one integral.
* `prime_sum_tendsto`: for compactly supported `g` the prime sum is a finite sum uniformly in `σ`
  (`prime_sum_finite`), hence continuous at `σ = 0`.
* `primeSide_foldMap_eq`: for even `g`, `primeSide (foldMap g) = Σ aN 0 n (g(log n) + g(−log n))`
  (`GppEdgeLineFold.prime_reweight_even`).

Not here: the archimedean half (`LatticeEdgeArchPairing`), the pole compensator, and the assembly
against `weilForm`. No `sorry`, no axiom.
-/

open Complex Set MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId GppExplicitFormulaE1

namespace GppLatticeEdge

/-- The `n`-th real weight `Λ(n) n^{−(1+σ)}`. -/
noncomputable def aN (σ : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + σ))

lemma aN_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ aN σ n := by
  unfold aN
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma summable_aN {σ : ℝ} (hσ : 0 < σ) : Summable (aN σ) := by
  have hs : (1 : ℝ) < ((1 + σ : ℝ) : ℂ).re := by simp; linarith
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 : Summable fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((1 + σ : ℝ) : ℂ) n‖ :=
    summable_norm_iff.2 h
  refine h2.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aN]
  · simp only [aN, Nat.pos_iff_ne_zero.mp hn, if_false]
    simp only [Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]


/-- The `n`-th Dirichlet term of `Λ` at `s = 1 + σ + i sg τ`: `a_n(σ) · e^{−i τ (sg log n)}`. -/
lemma lseries_term_eq (σ τ sg : ℝ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + (σ : ℂ) + sg * τ * Complex.I) n =
      (aN σ n : ℂ) * Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, aN]
  · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hnC, hlog]
    have ha : (aN σ n : ℂ) = (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (-(Real.log n * (1 + σ) : ℝ)) := by
      unfold aN
      rw [Real.rpow_def_of_pos hnR]
      push_cast
      congr 2
      ring
    have hexp : Complex.exp (-((Real.log n * (1 + σ) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ))) =
        Complex.exp (-(((Real.log n : ℝ) : ℂ) * (1 + (σ : ℂ) + sg * τ * Complex.I))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ha, div_eq_mul_inv, ← Complex.exp_neg,
      mul_assoc (ArithmeticFunction.vonMangoldt n : ℂ) (Complex.exp _) (Complex.exp _), hexp]


lemma re_phase (τ v : ℝ) : (-(Complex.I * (τ : ℂ) * (v : ℂ))).re = 0 := by simp

lemma integral_hline_phase {g : ℝ → ℝ} (hg : IsTestFunction g) (v : ℝ) :
    ∫ τ : ℝ, hline g τ * Complex.exp (-(Complex.I * τ * v)) = ((2 * Real.pi : ℝ) : ℂ) * (g v : ℂ) := by
  have h := inversion hg v
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have e : ∀ τ : ℝ, hline g τ * Complex.exp (-(Complex.I * τ * v)) =
      Complex.exp (-(Complex.I * τ * v)) * hline g τ := fun τ => mul_comm _ _
  simp_rw [e]
  generalize (∫ τ : ℝ, Complex.exp (-(Complex.I * τ * v)) * hline g τ) = J at h ⊢
  rw [h]; push_cast; field_simp

/-- **The prime pairing at height `Re Δ = 1 + σ`, `σ > 0`**:
`∫ ĝ(τ) · (−L(Λ, 1 + σ + i sg τ)) dτ = −2π Σ_n Λ(n) n^{−(1+σ)} g(sg log n)`. -/
theorem prime_pairing {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ : 0 < σ) (sg : ℝ) :
    ∫ τ : ℝ, hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (1 + (σ : ℂ) + sg * τ * Complex.I)) =
      -(((2 * Real.pi : ℝ) : ℂ)) * ((∑' n : ℕ, aN σ n * g (sg * Real.log n) : ℝ) : ℂ) := by
  set F : ℕ → ℝ → ℂ := fun n τ =>
    hline g τ * (-((aN σ n : ℂ) * Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ))))) with hF
  have hLS : ∀ τ : ℝ, hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (1 + (σ : ℂ) + sg * τ * Complex.I)) = ∑' n : ℕ, F n τ := by
    intro τ
    unfold LSeries
    simp_rw [lseries_term_eq σ τ sg]
    simp only [hF]
    rw [← tsum_neg, ← tsum_mul_left]
  simp_rw [hLS]
  have hphase : ∀ n : ℕ, Continuous (fun τ : ℝ => Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ)))) :=
    fun n => by fun_prop
  have hInt : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have h1 : Integrable (fun τ : ℝ => hline g τ * Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ)))) := by
      refine (hline_integrable hg).mul_bdd (c := 1) (hphase n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ => ?_)
      rw [Complex.norm_exp, re_phase τ (sg * Real.log n), Real.exp_zero]
    have := h1.const_mul (-(aN σ n : ℂ))
    refine this.congr (ae_of_all _ fun τ => ?_)
    simp only [hF]; ring
  have hnorm : ∀ n : ℕ, ∫ τ : ℝ, ‖F n τ‖ = aN σ n * ∫ τ : ℝ, ‖hline g τ‖ := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hF, norm_mul, norm_neg, Complex.norm_exp]
    have := re_phase τ (sg * Real.log n)
    rw [this, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (aN_nonneg σ n)]
    ring
  have hsum : Summable fun n : ℕ => ∫ τ : ℝ, ‖F n τ‖ := by
    simp_rw [hnorm]
    exact (summable_aN hσ).mul_right _
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  have hcoef : ∀ n : ℕ, ∫ τ : ℝ, F n τ = -(((2 * Real.pi : ℝ) : ℂ)) * ((aN σ n * g (sg * Real.log n) : ℝ) : ℂ) := by
    intro n
    have e : ∀ τ : ℝ, F n τ = -(aN σ n : ℂ) * (hline g τ * Complex.exp (-(Complex.I * τ * ((sg * Real.log n : ℝ) : ℂ)))) := by
      intro τ; simp only [hF]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_hline_phase hg]
    push_cast; ring
  simp_rw [hcoef]
  have hs2 : Summable fun n : ℕ => aN σ n * g (sg * Real.log n) := by
    obtain ⟨M, hM⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
    refine Summable.of_norm_bounded ((summable_aN hσ).mul_right M) (fun n => ?_)
    rw [norm_mul, Real.norm_of_nonneg (aN_nonneg σ n)]
    exact mul_le_mul_of_nonneg_left (hM _) (aN_nonneg σ n)
  rw [tsum_mul_left]
  congr 1
  rw [Complex.ofReal_tsum]


lemma continuous_aN (n : ℕ) : Continuous (fun σ : ℝ => aN σ n) := by
  by_cases hn : n = 0
  · subst hn
    simp [aN]
    exact continuous_const
  · unfold aN
    refine continuous_const.mul (Continuous.rpow continuous_const (by fun_prop) (fun _ => ?_))
    exact Or.inl (Nat.cast_ne_zero.2 hn)

/-- For `g` with compact support the prime sum is a finite sum, uniformly in `σ`. -/
lemma prime_sum_finite {g : ℝ → ℝ} (hg : HasCompactSupport g) {sg : ℝ} (hsg : |sg| = 1) :
    ∃ N : ℕ, ∀ σ : ℝ, ∀ n : ℕ, N < n → aN σ n * g (sg * Real.log n) = 0 := by
  obtain ⟨R, hR0, hR⟩ := hg.exists_pos_le_norm
  refine ⟨⌈Real.exp R⌉₊, fun σ n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
    exact_mod_cast this
  have hle : Real.exp R ≤ n := by
    have h1 : Real.exp R ≤ (⌈Real.exp R⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp R⌉₊ : ℝ) ≤ n := by exact_mod_cast hn.le
    exact h1.trans h2
  have hlog : R ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).2 hle
  have hnorm : R ≤ ‖sg * Real.log n‖ := by
    rw [Real.norm_eq_abs, abs_mul, hsg, one_mul, abs_of_nonneg (by linarith)]
    exact hlog
  rw [hR _ hnorm, mul_zero]


lemma continuous_prime_sum {g : ℝ → ℝ} (hg : HasCompactSupport g) {sg : ℝ} (hsg : |sg| = 1) :
    Continuous (fun σ : ℝ => ∑' n : ℕ, aN σ n * g (sg * Real.log n)) := by
  obtain ⟨N, hN⟩ := prime_sum_finite hg hsg
  have : (fun σ : ℝ => ∑' n : ℕ, aN σ n * g (sg * Real.log n)) =
      fun σ => ∑ n ∈ Finset.range (N + 1), aN σ n * g (sg * Real.log n) := by
    funext σ
    refine tsum_eq_sum (fun n hn => ?_)
    exact hN σ n (by simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn)
  rw [this]
  exact continuous_finsetSum _ (fun n _ => (continuous_aN n).mul continuous_const)

theorem prime_sum_tendsto {g : ℝ → ℝ} (hg : HasCompactSupport g) {sg : ℝ} (hsg : |sg| = 1) :
    Filter.Tendsto (fun σ : ℝ => ∑' n : ℕ, aN σ n * g (sg * Real.log n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, aN 0 n * g (sg * Real.log n))) :=
  ((continuous_prime_sum hg hsg).tendsto 0).mono_left nhdsWithin_le_nhds


/-- `Λ'/Λ = g_∞ + ζ'/ζ` on `Re s ≥ 1`, `s ≠ 1` (the in-tree `lamLog_split` is the case `Re s = 1`). -/
theorem lamLog_split_ge {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    GppLatticeShadow.lamLog s = GppArchimedeanScattering.gInf s + deriv riemannZeta s / riemannZeta s := by
  have hpos : 0 < s.re := by linarith
  have hev : completedRiemannZeta =ᶠ[𝓝 s] fun z => Gammaℝ z * riemannZeta z := by
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
      (show s ∈ Complex.re ⁻¹' Set.Ioi 0 from hpos)] with z hz
    exact GppCompletedZetaReality.completedZeta_eq_GammaR_mul_zeta hz
  have hp := GppShadowTimeDelay.half_ne_neg_nat hpos
  have hG := GppShadowTimeDelay.differentiableAt_gammaR hp
  have hZ := differentiableAt_riemannZeta hs1
  have hG0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have hZ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  have hm : HasDerivAt (fun z => Gammaℝ z * riemannZeta z)
      (deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s) s :=
    hG.hasDerivAt.mul hZ.hasDerivAt
  unfold GppLatticeShadow.lamLog
  rw [hev.deriv_eq, hm.deriv,
    GppCompletedZetaReality.completedZeta_eq_GammaR_mul_zeta hpos,
    GppShadowTimeDelay.deriv_gammaR_eq hp hG0]
  field_simp


/-- On `Re s > 1`: `Λ'/Λ(s) = g_∞(s) − Σ Λ(n) n^{−s}`. -/
theorem lamLog_eq_sub_lseries {s : ℂ} (hs : 1 < s.re) :
    GppLatticeShadow.lamLog s = GppArchimedeanScattering.gInf s -
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have h1 : s ≠ 1 := by
    intro h; rw [h] at hs; simp at hs
  rw [lamLog_split_ge hs.le h1, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  ring

/-- For even `g`, the Weil-line prime side of `foldMap g` is the edge sum `Σ Λ(n) n⁻¹ (g(log n) + g(−log n))`. -/
theorem primeSide_foldMap_eq {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) :
    GppWeilLadder.primeSide (GppEdgeLineFold.foldMap g) =
      ∑' n : ℕ, aN 0 n * (g (Real.log n) + g (-Real.log n)) := by
  unfold GppWeilLadder.primeSide
  refine tsum_congr (fun n => ?_)
  have h := GppEdgeLineFold.prime_reweight_even hg n
  have hs : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [aN, add_zero, hg (Real.log n)]
  rw [div_eq_mul_inv, mul_assoc, hs]
  have h2 : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  rw [h2]
  rw [mul_assoc] at h
  linarith


lemma norm_lseries_term (σ τ sg : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + (σ : ℂ) + sg * τ * Complex.I) n‖ =
      aN σ n := by
  rw [lseries_term_eq, norm_mul, Complex.norm_exp, re_phase, Real.exp_zero, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (aN_nonneg σ n)]

lemma continuous_lseries_line {σ : ℝ} (hσ : 0 < σ) (sg : ℝ) :
    Continuous (fun τ : ℝ => LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (1 + (σ : ℂ) + sg * τ * Complex.I)) := by
  unfold LSeries
  refine continuous_tsum (u := aN σ) (fun n => ?_) (summable_aN hσ) (fun n τ => ?_)
  · simp_rw [lseries_term_eq σ _ sg n]
    fun_prop
  · exact (norm_lseries_term σ τ sg n).le

lemma norm_lseries_line_le {σ : ℝ} (hσ : 0 < σ) (sg τ : ℝ) :
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (1 + (σ : ℂ) + sg * τ * Complex.I)‖ ≤ ∑' n, aN σ n := by
  unfold LSeries
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_lseries_term] using summable_aN hσ
  · simp only [norm_lseries_term]; exact le_rfl

theorem integrable_hline_mul_lseries {g : ℝ → ℝ} (hg : IsTestFunction g) {σ : ℝ} (hσ : 0 < σ)
    (sg : ℝ) :
    Integrable (fun τ : ℝ => hline g τ * (-LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (1 + (σ : ℂ) + sg * τ * Complex.I))) := by
  refine ((hline_integrable hg).norm.mul_const (∑' n, aN σ n)).mono' ?_ ?_
  · exact (hline_continuous hg).aestronglyMeasurable.mul
      (continuous_lseries_line hσ sg).neg.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun τ => ?_
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_lseries_line_le hσ sg τ) (norm_nonneg _)

end GppLatticeEdge

#print axioms GppLatticeEdge.lamLog_split_ge
#print axioms GppLatticeEdge.lamLog_eq_sub_lseries
#print axioms GppLatticeEdge.prime_pairing
#print axioms GppLatticeEdge.integrable_hline_mul_lseries
#print axioms GppLatticeEdge.prime_sum_tendsto
#print axioms GppLatticeEdge.primeSide_foldMap_eq
