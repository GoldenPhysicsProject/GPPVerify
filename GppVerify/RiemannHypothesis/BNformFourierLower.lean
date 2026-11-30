import GppVerify.RiemannHypothesis.ArchimedeanFrequencySplit
import GppVerify.RiemannHypothesis.BNPositivity
import GppVerify.RiemannHypothesis.KineticSymbolLogBound
import GppVerify.RiemannHypothesis.RungZeroPositivity

/-!
# Plancherel on the critical line, and the Fourier-side lower bound of `B_N`

For a real test function `g` (`IsTestFunction`), `h(r) = hline g r = ĝ(1/2 + ir)` is the Fourier transform
of `g` in the variable `r`. This file proves three statements about the form `BNform` of OB-6.

* `hline_plancherel`: `∫ ‖h(r)‖² dr = 2π ∫ g²`  (`= 2π · autocorr g 0`).
* `archimedeanTerm_ge_kinetic`: for `R ≥ 0`,

    `(a(R) + C∞) · ‖g‖² − a(R) · band_R g ≤ archimedeanTerm (autocorr g)`,

  with `a = kineticSymbol` (`Re ψ(1/4 + iλ/2) − ψ(1/4)`), `C∞ = archimedeanFloor`,
  `‖g‖² = autocorr g 0` and `band_R g = (1/2π) ∫_{−R}^{R} ‖h(r)‖² dr`.
* `BNform_ge_kinetic` (the Fourier-side lower bound): for `g` supported in `[−L/2, L/2]`, every
  cutoff `N` and `R ≥ 0`,

    `(θ(N) + κ_L) · ‖g‖² + a(R) · (‖g‖² − band_R g) ≤ B_N(g)`,

  where `θ(N) = Σ_{p ≤ N} log p` and `κ_L = C∞ + L − 2 sinh(L/2)`.

Proof. The pole term of an autocorrelation is `2(C² − S²)`, a difference of squares; it is bounded below
by `(L − 2 sinh(L/2)) ‖g‖²` (`poleTerm_autocorr_ge_wide`). The archimedean term is
`(1/2π) ∫ ‖h‖² (Re ψ − log π)` (`archimedeanTerm_autocorr_eq`), and `Re ψ − log π = a + C∞`. The symbol
`a` is even in `r` (`kineticSymbol_abs`, from `ψ(z̄) = conj ψ(z)`), nonnegative, and nondecreasing on
`[0, ∞)`, so `a ≥ a(R)` outside the band and `a ≥ 0` inside it; Plancherel gives `(1/2π) ∫ ‖h‖² = ‖g‖²`.
The integral is split at `|r| = R` as in `archimedeanTerm_autocorr_ge`.

No hypothesis beyond the stated support and smoothness; no sorry, no axiom; no zero of `ζ`.
-/

open MeasureTheory Complex SchwartzMap FourierTransform Set
open GppMeyerSpectralWeil GppExplicitFormulaE1 GppArchimedeanId GppArchimedeanFrequencySplit
open GppArithmeticReflection
open scoped ContDiff

noncomputable section

namespace GppBNformFourier

/-- `shiftedSchwartz` at `σ = 1/2` is `g` itself. -/
theorem shiftedSchwartz_half_apply {g : ℝ → ℝ} (hg : IsTestFunction g) (u : ℝ) :
    (shiftedSchwartz hg (1 / 2)) u = (g u : ℂ) := by
  show shifted g (1 / 2) u = _
  simp [shifted]

/-- **Plancherel on the critical line:** `∫ ‖ĝ(1/2 + ir)‖² dr = 2π ∫ g²`. -/
theorem hline_plancherel {g : ℝ → ℝ} (hg : IsTestFunction g) :
    ∫ r : ℝ, ‖hline g r‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, g x ^ 2 := by
  have h1 : ∀ r : ℝ, ‖hline g r‖ ^ 2 = ‖(𝓕 (shiftedSchwartz hg (1 / 2))) (-r / (2 * Real.pi))‖ ^ 2 := by
    intro r; rw [hline_eq_fourier hg]
  simp_rw [h1]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : ∫ r : ℝ, ‖(𝓕 (shiftedSchwartz hg (1 / 2))) (-r / (2 * Real.pi))‖ ^ 2 =
      2 * Real.pi * ∫ ξ : ℝ, ‖(𝓕 (shiftedSchwartz hg (1 / 2))) ξ‖ ^ 2 := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ => ‖(𝓕 (shiftedSchwartz hg (1 / 2))) ξ‖ ^ 2) (-(2 * Real.pi)⁻¹)
    have hfun : (fun r : ℝ => ‖(𝓕 (shiftedSchwartz hg (1 / 2))) (-r / (2 * Real.pi))‖ ^ 2) =
        fun r : ℝ => ‖(𝓕 (shiftedSchwartz hg (1 / 2))) (-(2 * Real.pi)⁻¹ * r)‖ ^ 2 := by
      funext r; congr 3; field_simp
    rw [hfun, hcomp, smul_eq_mul]
    congr 1
    rw [abs_inv, abs_neg, abs_of_pos (by positivity), inv_inv]
  rw [h2, SchwartzMap.integral_norm_sq_fourier]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ‖(shiftedSchwartz hg (1 / 2)) x‖ ^ 2 = g x ^ 2
  rw [shiftedSchwartz_half_apply hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]


/-! ### Evenness of the kinetic symbol -/

/-- `Re ψ(z_r) = Re ψ(1/4 + i|r|/2)`: the real part of the digamma on the critical line is even. -/
theorem re_digamma_zq_abs (r : ℝ) :
    (Complex.digamma (zq r)).re = (Complex.digamma ⟨1 / 4, |r| / 2⟩).re := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, zq_eq]
  · rw [abs_of_nonpos h]
    have hc : zq r = (starRingEnd ℂ) ⟨1 / 4, -r / 2⟩ := by
      apply Complex.ext <;> simp [zq]
      ring
    have hnp : ∀ m : ℕ, (⟨1 / 4, -r / 2⟩ : ℂ) ≠ -m := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hc, GppDigammaQuarterSech.digamma_conj hnp, Complex.conj_re]

theorem kineticSymbol_abs (r : ℝ) :
    GppKinetic.kineticSymbol r = GppKinetic.kineticSymbol |r| := by
  unfold GppKinetic.kineticSymbol
  have := re_digamma_zq_abs r
  rw [zq_eq] at this
  rw [this]

/-! ### The Fourier-side lower bound -/

/-- `band_R g = (1/2π) ∫_{−R}^{R} ‖ĝ(1/2 + ir)‖² dr`, the Fourier-side energy of `g` in the band `|r| ≤ R`. -/
def bandR (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r in Icc (-R) R, ‖hline g r‖ ^ 2

/-- `archimedeanFloor = Re ψ(1/4) − log π`. -/
theorem floor_eq : GppArchimedeanFloor.archimedeanFloor =
    (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re - Real.log Real.pi := by
  rw [GppKinetic.digamma_quarter_re]; unfold GppArchimedeanFloor.archimedeanFloor; ring

/-- `Re ψ(z_r) = a(r) + Re ψ(1/4)`. -/
theorem re_digamma_zq_eq (r : ℝ) :
    (Complex.digamma (zq r)).re =
      GppKinetic.kineticSymbol r + (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re := by
  unfold GppKinetic.kineticSymbol
  rw [zq_eq]; ring

/-- Pointwise: outside the band the shifted symbol `Re ψ − log π − c_R` is nonnegative, where
`c_R = a(R) + archimedeanFloor`. -/
theorem shifted_nonneg_outside {R r : ℝ} (hR : 0 ≤ R) (hr : R ≤ |r|) :
    0 ≤ (Complex.digamma (zq r)).re - Real.log Real.pi -
      (GppKinetic.kineticSymbol R + GppArchimedeanFloor.archimedeanFloor) := by
  have hmono : GppKinetic.kineticSymbol R ≤ GppKinetic.kineticSymbol |r| :=
    GppKinetic.kineticSymbol_monotoneOn (Set.mem_Ici.2 hR) (Set.mem_Ici.2 (abs_nonneg r)) hr
  have h1 := re_digamma_zq_eq r
  rw [kineticSymbol_abs r] at h1
  rw [h1, floor_eq]
  linarith

/-- Inside the band the shifted symbol is at least `−a(R)`. -/
theorem shifted_ge_inside (R r : ℝ) :
    -GppKinetic.kineticSymbol R ≤ (Complex.digamma (zq r)).re - Real.log Real.pi -
      (GppKinetic.kineticSymbol R + GppArchimedeanFloor.archimedeanFloor) := by
  have h1 := re_digamma_zq_eq r
  have h0 : 0 ≤ GppKinetic.kineticSymbol |r| := GppKinetic.kineticSymbol_nonneg (abs_nonneg r)
  rw [kineticSymbol_abs r] at h1
  rw [h1, floor_eq]
  linarith


/-- **Archimedean term, kinetic lower bound.** For a real test function `g` and `R ≥ 0`,

`(a(R) + C∞) ‖g‖² − a(R) · band_R g ≤ archimedeanTerm (autocorr g)`, with `C∞ = archimedeanFloor`. -/
theorem archimedeanTerm_ge_kinetic {g : ℝ → ℝ} (hg : IsTestFunction g) {R : ℝ} (hR : 0 ≤ R) :
    (GppKinetic.kineticSymbol R + GppArchimedeanFloor.archimedeanFloor) * autocorr g 0 -
        GppKinetic.kineticSymbol R * bandR g R ≤
      GppArchimedeanFloor.archimedeanTerm (autocorr g) := by
  set c : ℝ := GppKinetic.kineticSymbol R + GppArchimedeanFloor.archimedeanFloor with hc
  set F : ℝ → ℝ := fun r => ‖hline g r‖ ^ 2 *
    ((Complex.digamma (zq r)).re - Real.log Real.pi - c) with hF
  have hFint : Integrable F := by
    have h1 := integrable_sq_mul_re hg
    have h2 := (integrable_sq hg).mul_const (Real.log Real.pi + c)
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [hF, Pi.sub_apply]; ring
  have hfull : ∫ r : ℝ, F r =
      2 * Real.pi * GppArchimedeanFloor.archimedeanTerm (autocorr g)
        - c * (2 * Real.pi * autocorr g 0) := by
    have heq := archimedeanTerm_autocorr_eq hg
    have hs : ∫ r : ℝ, F r = (∫ r : ℝ, ‖hline g r‖ ^ 2 *
        ((Complex.digamma (zq r)).re - Real.log Real.pi)) - c * ∫ r : ℝ, ‖hline g r‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_sub _ ((integrable_sq hg).const_mul _)]
      · congr 1; funext r; simp only [hF]; ring
      · have h1 := integrable_sq_mul_re hg
        have h2 := (integrable_sq hg).mul_const (Real.log Real.pi)
        refine (h1.sub h2).congr (Filter.Eventually.of_forall fun r => ?_)
        simp only [Pi.sub_apply]; ring
    rw [hs, integral_sq hg, heq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  -- outside the band `F ≥ 0`
  have hcompl : ∀ r ∈ (Icc (-R) R)ᶜ, 0 ≤ F r := by
    intro r hr
    have hr' : R ≤ |r| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hr
      rcases hr with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h.le
    exact mul_nonneg (sq_nonneg _) (shifted_nonneg_outside hR hr')
  -- inside the band `F ≥ −a(R) w`
  have hband : ∫ r in Icc (-R) R, (-GppKinetic.kineticSymbol R) * ‖hline g r‖ ^ 2 ≤
      ∫ r in Icc (-R) R, F r := by
    refine setIntegral_mono_on ((integrable_sq hg).const_mul _).integrableOn hFint.integrableOn
      measurableSet_Icc fun r _ => ?_
    have h := shifted_ge_inside R r
    have hw : 0 ≤ ‖hline g r‖ ^ 2 := sq_nonneg _
    show (-GppKinetic.kineticSymbol R) * ‖hline g r‖ ^ 2 ≤ ‖hline g r‖ ^ 2 *
      ((Complex.digamma (zq r)).re - Real.log Real.pi - c)
    nlinarith
  have hsplit := integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hFint
  have hnn : 0 ≤ ∫ r in (Icc (-R) R)ᶜ, F r :=
    setIntegral_nonneg measurableSet_Icc.compl hcompl
  have hlow : (-GppKinetic.kineticSymbol R) * ∫ r in Icc (-R) R, ‖hline g r‖ ^ 2 ≤ ∫ r : ℝ, F r := by
    rw [← integral_const_mul]
    linarith
  rw [hfull] at hlow
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 1 / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hlow h2pi.le
  have e : 1 / (2 * Real.pi) * (2 * Real.pi * GppArchimedeanFloor.archimedeanTerm (autocorr g)
      - c * (2 * Real.pi * autocorr g 0)) =
      GppArchimedeanFloor.archimedeanTerm (autocorr g) - c * autocorr g 0 := by
    field_simp
  rw [e] at this
  unfold bandR
  nlinarith


/-- **The Fourier-side lower bound of `B_N`.** For a test function supported in `[−L/2, L/2]`, every
cutoff `N` and every `R ≥ 0`,

`(θ(N) + κ_L) ‖g‖² + a(R) (‖g‖² − band_R g) ≤ B_N(g)`,

with `θ(N) = Σ_{p ≤ N} log p`, `κ_L = C∞ + L − 2 sinh(L/2)` (`kappa`), `a = kineticSymbol`,
`‖g‖² = autocorr g 0` and `band_R g` the Fourier-side energy in `|r| ≤ R`. The signed pole is handled
by the in-tree bound `poleTerm_autocorr_ge_wide`; the archimedean term by `archimedeanTerm_ge_kinetic`. -/
theorem BNform_ge_kinetic {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ y : ℝ, L / 2 < |y| → g y = 0) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((∑ p ∈ GppShiftPresentation.primesUpTo N, Real.log p) + GppShiftPresentation.kappa L) *
        autocorr g 0 + GppKinetic.kineticSymbol R * (autocorr g 0 - bandR g R) ≤
      GppShiftPresentation.BNform N g := by
  have h1 := GppShiftPresentation.poleTerm_autocorr_ge_wide hf hc hL hs
  have h2 := archimedeanTerm_ge_kinetic (⟨hf, hc⟩ : IsTestFunction g) hR
  unfold GppShiftPresentation.BNform GppShiftPresentation.massDefectSum GppShiftPresentation.kappa
  nlinarith [h1, h2]

end GppBNformFourier

#print axioms GppBNformFourier.hline_plancherel
#print axioms GppBNformFourier.archimedeanTerm_ge_kinetic
#print axioms GppBNformFourier.BNform_ge_kinetic
