import GppVerify.RiemannHypothesis.KineticFormUpper

/-!
# An upper bound for `B_N` on the test domain

For a real test function `g` supported in `[−L/2, L/2]`, with `‖g‖² = autocorr g 0`:

* `poleTerm_autocorr_le`: `poleTerm (autocorr g) ≤ (2 sinh(L/2) + L) ‖g‖²` (the mirror of the in-tree lower
  bound `(L − 2 sinh(L/2)) ‖g‖² ≤ poleTerm`), from `poleTerm = 2(C² − S²) ≤ 2 C²` and the exact
  Cauchy–Schwarz constant `∫_{−L/2}^{L/2} cosh(y/2)² dy = sinh(L/2) + L/2`;
* `archimedeanTerm_eq_kinetic`: `archimedeanTerm (autocorr g) = C∞ ‖g‖² + (1/2π) ∫ ‖ĝ‖² a`;
* `BNform_le`: if `‖g′‖² ≤ t² ‖g‖²` with `t > 0`, then for every cutoff `N`

    `B_N(g) ≤ ‖g‖² · (θ(N) + C∞ + 2 sinh(L/2) + L + log(1 + t) + A₀)`.

No hypothesis beyond the stated support and smoothness; no sorry, no axiom; no zero of `ζ`.
-/

open MeasureTheory Complex Set intervalIntegral
open GppMeyerSpectralWeil GppExplicitFormulaE1 GppArchimedeanId GppArchimedeanFrequencySplit
open GppArithmeticReflection GppShiftPresentation
open scoped ContDiff

noncomputable section

namespace GppBNformUpper

theorem integral_cosh_sq (L : ℝ) :
    ∫ y in (-(L / 2))..(L / 2), Real.cosh (y / 2) ^ 2 = Real.sinh (L / 2) + L / 2 := by
  have h1 : ∀ y : ℝ, Real.cosh (y / 2) ^ 2 = (Real.cosh y + 1) / 2 := by
    intro y
    have h2 := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h2
    nlinarith [Real.cosh_sq (y / 2)]
  simp_rw [h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Real.continuous_cosh.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x)
      (Real.continuous_cosh.intervalIntegrable _ _)]
  simp [Real.sinh_neg]
  ring

/-- **Cauchy–Schwarz against `cosh(y/2)`, exact constant.** -/
theorem cosh_cauchy_schwarz {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    (∫ y, f y * Real.cosh (y / 2)) ^ 2 ≤ (∫ y, f y ^ 2) * (Real.sinh (L / 2) + L / 2) := by
  have ha : 0 ≤ L / 2 := by linarith
  have hS : ∫ y, f y * Real.cosh (y / 2) = ∫ y in (-(L / 2))..(L / 2), f y * Real.cosh (y / 2) :=
    integral_eq_interval ha (fun y hy => by rw [hs y hy, zero_mul])
  have hA : ∫ y, f y ^ 2 = ∫ y in (-(L / 2))..(L / 2), f y ^ 2 :=
    integral_eq_interval ha (fun y hy => by rw [hs y hy]; ring)
  rw [hS, hA, ← integral_cosh_sq L]
  have hc1 : Continuous fun y : ℝ => f y ^ 2 := hf.pow 2
  have hc2 : Continuous fun y : ℝ => f y * Real.cosh (y / 2) := hf.mul (by fun_prop)
  have hc3 : Continuous fun y : ℝ => Real.cosh (y / 2) ^ 2 := by fun_prop
  have hdisc : discrim (∫ y in (-(L / 2))..(L / 2), f y ^ 2)
      (-2 * ∫ y in (-(L / 2))..(L / 2), f y * Real.cosh (y / 2))
      (∫ y in (-(L / 2))..(L / 2), Real.cosh (y / 2) ^ 2) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have hnn : 0 ≤ ∫ y in (-(L / 2))..(L / 2), (t * f y - Real.cosh (y / 2)) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun y _ => sq_nonneg _)
    have hexp : ∫ y in (-(L / 2))..(L / 2), (t * f y - Real.cosh (y / 2)) ^ 2 =
        t * t * (∫ y in (-(L / 2))..(L / 2), f y ^ 2)
          + (-2 * (∫ y in (-(L / 2))..(L / 2), f y * Real.cosh (y / 2))) * t
          + ∫ y in (-(L / 2))..(L / 2), Real.cosh (y / 2) ^ 2 := by
      have e : ∀ y : ℝ, (t * f y - Real.cosh (y / 2)) ^ 2 =
          t * t * f y ^ 2 + (-2 * t) * (f y * Real.cosh (y / 2)) + Real.cosh (y / 2) ^ 2 := by
        intro y; ring
      simp_rw [e]
      rw [intervalIntegral.integral_add
        (((hc1.const_mul (t * t)).intervalIntegrable _ _).add
          ((hc2.const_mul (-2 * t)).intervalIntegrable _ _)) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_add ((hc1.const_mul (t * t)).intervalIntegrable _ _)
          ((hc2.const_mul (-2 * t)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  unfold discrim at hdisc
  nlinarith [hdisc]

/-- **The pole term, upper bound.** -/
theorem poleTerm_autocorr_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ y : ℝ, L / 2 < |y| → f y = 0) :
    poleTerm (autocorr f) ≤ (2 * Real.sinh (L / 2) + L) * autocorr f 0 := by
  rw [poleTerm_autocorr_eq hf hc, GppRungZeroPositivity.autocorr_zero_eq]
  have h := cosh_cauchy_schwarz hf.continuous hL hs
  nlinarith [sq_nonneg (∫ y, f y * Real.sinh (y / 2))]



/-- **The archimedean term of an autocorrelation is the kinetic form plus `C∞ ‖g‖²`:**
`archimedeanTerm (autocorr g) = C∞ · ‖g‖² + (1/2π) ∫ ‖ĝ‖² a`. -/
theorem archimedeanTerm_eq_kinetic {g : ℝ → ℝ} (hg : IsTestFunction g) :
    GppArchimedeanFloor.archimedeanTerm (autocorr g) =
      GppArchimedeanFloor.archimedeanFloor * autocorr g 0 +
        (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r := by
  have hint1 : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2) := integrable_sq hg
  have hkin : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r) := by
    have h1 := integrable_sq_mul_re hg
    have h2 := hint1.mul_const (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]
    rw [GppBNformFourier.re_digamma_zq_eq r]; ring
  have hsplit : ∀ r : ℝ, ‖hline g r‖ ^ 2 * ((Complex.digamma (zq r)).re - Real.log Real.pi) =
      ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r +
        GppArchimedeanFloor.archimedeanFloor * ‖hline g r‖ ^ 2 := by
    intro r
    rw [GppBNformFourier.re_digamma_zq_eq r, GppBNformFourier.floor_eq]; ring
  rw [archimedeanTerm_autocorr_eq hg]
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add hkin (hint1.const_mul _), MeasureTheory.integral_const_mul,
    integral_sq hg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Upper bound for `B_N`.** For `g` supported in `[−L/2, L/2]` with `‖g′‖² ≤ t² ‖g‖²` (`t > 0`),
every cutoff `N`:

`B_N(g) ≤ ‖g‖² · (θ(N) + C∞ + 2 sinh(L/2) + L + log(1 + t) + A₀)`. -/
theorem BNform_le {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ y : ℝ, L / 2 < |y| → g y = 0) (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hbd : autocorr (deriv g) 0 ≤ t ^ 2 * autocorr g 0) :
    BNform N g ≤ autocorr g 0 *
      ((∑ p ∈ primesUpTo N, Real.log p) + GppArchimedeanFloor.archimedeanFloor +
        (2 * Real.sinh (L / 2) + L) + Real.log (1 + t) + GppKineticUpper.A0) := by
  have htf : IsTestFunction g := ⟨hf, hc⟩
  have h1 := poleTerm_autocorr_le hf hc hL hs
  have h2 := archimedeanTerm_eq_kinetic htf
  have h3 := GppKineticUpper.kineticForm_le htf ht hbd
  unfold BNform massDefectSum
  nlinarith [h1, h2, h3]

end GppBNformUpper

#print axioms GppBNformUpper.poleTerm_autocorr_le
#print axioms GppBNformUpper.BNform_le
