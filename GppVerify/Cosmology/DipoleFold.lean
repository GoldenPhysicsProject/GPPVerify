import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import GppVerify.Cosmology.UnifiedDipole

/-!
# The Dipole Fold: One Source, Two Sheets

Daniel Toupin, 2026-12-22: the universe is folded, `ω` and `1/ω` are the same
thing. The shadow partner of a source is not a second population below the
flux threshold; it is the same source read from the other sheet of the fold.
A flux threshold cuts the fold, so the catalog counts one sheet and the
reciprocal reading is missing. This module formalizes that mechanism at
exact scope.

Source paper: `unified_dipole_v1-1-5` (Haar Self-Duality, Primordial Shadow
Structure, and the Cosmic Dipole Anomaly). The bare shadow eigenvalue
`Re κ̄₁ = -2/(1+λ²)` is already proved in `UnifiedDipole.lean`; here we add:

- `fold_involutive`, `fold_fixed_iff` — the fold `ω ↦ ω⁻¹` on `ℝ⁺`, unique
  positive fixed point `ω = 1` (the crease / seam).
- `sheetRep_fold`, `sheetRep_ge_one`, `sheetRep_eq_iff` — the one-sheet
  representative `max ω ω⁻¹`; the quotient by the fold is one sheet, and a
  representative determines exactly the pair `{ω, ω⁻¹}`.
- `threshold_cut` — a threshold below the crease detects one sheet only:
  the reciprocal reading of a detected source above `1/ω₀` falls below `ω₀`.
- `missing_fraction` — in log coordinates the missing fraction of a
  power-law Haar count is `exp (-2 * x * a) = ω₀ ^ (2x)` for threshold
  `ω₀ = exp (-a)`; at the crease scale `a = 1/2` this is `exp (-x)`
  (`missing_fraction_crease`, Formula A).
- `physical_eigenvalue` — `Re κ₁ = -2π/(1+λ²)` (archimedean `π` restored).
- `stieltjes_average` — survey average of the eigenvalue against the
  Lorentzian spectral weight `1/(x²+λ²)` is `-2π/(x+1)`.
- `formulaA` — enhancement `1 + exp (-x) * 2π/(x+1)`, exceeding `1`.
- `formulaA_deriv`, `formulaA_slope_neg`, `coherent_slope_zero` — the
  discriminant: the fold mechanism predicts a strictly negative slope in
  the source-count slope `x`; every coherent-velocity model predicts
  slope `0`.

Exact scope: these are the mathematical statements of the mechanism.
The four-survey fit is empirical data; the theorems above are the
mechanism's mathematics.
-/

namespace GppDipoleFold

open Real MeasureTheory Set

/-! ## The fold -/

/-- The fold on the multiplicative half-line: `ω ↦ 1/ω`. The two sheets are
    the two readings of one source; the fold identifies them. -/
noncomputable def fold (ω : ℝ) : ℝ := ω⁻¹

theorem fold_fold (ω : ℝ) : fold (fold ω) = ω := inv_inv ω

theorem fold_involutive : Function.Involutive fold := fun ω => inv_inv ω

/-- The crease: on the positive half-line the fold has the unique fixed
    point `ω = 1`. -/
theorem fold_fixed_iff {ω : ℝ} (hω : 0 < ω) : fold ω = ω ↔ ω = 1 := by
  constructor
  · intro h
    have h2 : ω ^ 2 = 1 := by
      have := congrArg (· * ω) h
      simp [fold, inv_mul_cancel₀ hω.ne'] at this
      nlinarith [this]
    nlinarith [sq_nonneg (ω - 1), h2, hω]
  · intro h; rw [h]; simp [fold]

/-- The fold swaps the sheets: above the crease maps below it. -/
theorem fold_lt_one {ω : ℝ} (hω : 1 < ω) : fold ω < 1 :=
  inv_lt_one_of_one_lt₀ hω

theorem one_lt_fold {ω : ℝ} (hω : 0 < ω) (h : ω < 1) : 1 < fold ω :=
  one_lt_inv_iff₀.mpr ⟨hω, h⟩

/-! ## One-sheet counting: the quotient by the fold -/

/-- The one-sheet representative of a source: the brighter of its two
    readings. The catalog sees this sheet. -/
noncomputable def sheetRep (ω : ℝ) : ℝ := max ω ω⁻¹

theorem sheetRep_fold (ω : ℝ) : sheetRep (fold ω) = sheetRep ω := by
  simp [sheetRep, fold, max_comm]

theorem sheetRep_ge_one {ω : ℝ} (hω : 0 < ω) : 1 ≤ sheetRep ω := by
  rcases lt_or_ge ω 1 with h | h
  · exact le_max_of_le_right (one_lt_inv_iff₀.mpr ⟨hω, h⟩).le
  · exact le_max_of_le_left h

/-- A one-sheet representative determines exactly the folded pair: two
    positive readings have the same representative iff they are the same
    source, `μ = ω` or `μ = fold ω`. Nothing else is identified. -/
theorem sheetRep_eq_iff {ω μ : ℝ} (hω : 0 < ω) (hμ : 0 < μ) :
    sheetRep ω = sheetRep μ ↔ μ = ω ∨ μ = fold ω := by
  constructor
  · intro h
    rcases le_total ω 1 with hω1 | hω1 <;> rcases le_total μ 1 with hμ1 | hμ1
    · have e1 : sheetRep ω = ω⁻¹ := max_eq_right (by
        rw [← one_div, le_div_iff₀ hω]; nlinarith [hω1, hω])
      have e2 : sheetRep μ = μ⁻¹ := max_eq_right (by
        rw [← one_div, le_div_iff₀ hμ]; nlinarith [hμ1, hμ])
      left; rw [e1, e2] at h; exact inv_injective h |>.symm
    · have e1 : sheetRep ω = ω⁻¹ := max_eq_right (by
        rw [← one_div, le_div_iff₀ hω]; nlinarith [hω1, hω])
      have e2 : sheetRep μ = μ := max_eq_left (by
        rw [← one_div, div_le_iff₀ hμ]; nlinarith [hμ1, hμ])
      right; rw [e1, e2] at h; exact h.symm
    · have e1 : sheetRep ω = ω := max_eq_left (by
        rw [← one_div, div_le_iff₀ hω]; nlinarith [hω1, hω])
      have e2 : sheetRep μ = μ⁻¹ := max_eq_right (by
        rw [← one_div, le_div_iff₀ hμ]; nlinarith [hμ1, hμ])
      right; rw [e1, e2] at h; rw [fold, h, inv_inv]
    · have e1 : sheetRep ω = ω := max_eq_left (by
        rw [← one_div, div_le_iff₀ hω]; nlinarith [hω1, hω])
      have e2 : sheetRep μ = μ := max_eq_left (by
        rw [← one_div, div_le_iff₀ hμ]; nlinarith [hμ1, hμ])
      left; rw [e1, e2] at h; exact h.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (sheetRep_fold ω).symm

/-! ## The threshold cuts the fold -/

/-- A flux threshold `ω₀` below the crease cuts the fold: a source detected
    above `1/ω₀` has its reciprocal reading below threshold. The catalog
    counts one sheet; the other reading of the same source is missing. -/
theorem threshold_cut {ω₀ ω : ℝ} (h₀ : 0 < ω₀) (hω : ω₀⁻¹ < ω) :
    fold ω < ω₀ := by
  have h : ω⁻¹ < (ω₀⁻¹)⁻¹ :=
    inv_strictAnti₀ (inv_pos.mpr h₀) hω
  rwa [inv_inv] at h

/-! ## The missing fraction -/

/-- Log-coordinate Haar count above log-threshold `a` for source-count
    slope `x > 0`: `∫ t in Ioi a, exp (-x * t) = exp (-x * a) / x`. -/
theorem haar_count {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (∫ t in Ioi a, Real.exp (-x * t)) = Real.exp (-x * a) / x := by
  have h := integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) a hx
  simp only [smul_eq_mul] at h
  rw [show (fun t => Real.exp (-x * t)) = (fun t => Real.exp (-(x * t))) by
    funext t; ring_nf]
  rw [h, integral_exp_neg_Ioi]
  field_simp

/-- The missing fraction: sources above `1/ω₀` (log-coordinate `a`, where
    `ω₀ = exp (-a)`) as a fraction of all detected sources above `ω₀`
    (log-coordinate `-a`), for a power-law Haar count of slope `x > 0`,
    is `exp (-2 * x * a)`. -/
theorem missing_fraction {x a : ℝ} (hx : 0 < x) :
    (∫ t in Ioi a, Real.exp (-x * t)) / (∫ t in Ioi (-a), Real.exp (-x * t))
      = Real.exp (-2 * x * a) := by
  rw [haar_count hx a, haar_count hx (-a)]
  rw [div_div_eq_mul_div]
  field_simp
  rw [← Real.exp_add]
  congr 1
  ring

/-- In threshold form: with `ω₀ = exp (-a)`, the missing fraction is
    `ω₀ ^ (2x)` (real power). -/
theorem missing_fraction_rpow {x a : ℝ} (hx : 0 < x) :
    (∫ t in Ioi a, Real.exp (-x * t)) / (∫ t in Ioi (-a), Real.exp (-x * t))
      = (Real.exp (-a)) ^ (2 * x) := by
  rw [missing_fraction hx,
    show (-2 * x * a) = (-a) * (2 * x) by ring, Real.exp_mul]

/-- At the crease scale `a = 1/2` (threshold `ω₀ = exp (-1/2)`, the fold
    fixed point in log coordinates at half the principal-series width),
    the missing fraction is `exp (-x)`: Formula A's factor. -/
theorem missing_fraction_crease {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (1 / 2 : ℝ), Real.exp (-x * t))
      / (∫ t in Ioi (-(1 / 2) : ℝ), Real.exp (-x * t))
      = Real.exp (-x) := by
  rw [missing_fraction hx]
  congr 1
  ring

/-! ## The shadow eigenvalue, physical normalization -/

/-- The physical dipole shadow eigenvalue: restoring the archimedean factor
    `π` to the bare eigenvalue of `UnifiedDipole.lean`,
    `Re κ₁(1 + iλ) = -2π/(1 + λ²) < 0`. The missing reciprocal reading
    anti-correlates at `ℓ = 1`; its absence enhances the dipole. -/
theorem physical_eigenvalue {lam : ℝ} (hlam : lam ≠ 0) :
    Real.pi * (((1 : ℂ) - Complex.I * lam)
      / (Complex.I * lam * (1 + Complex.I * lam))).re
      = -2 * Real.pi / (1 + lam ^ 2) := by
  rw [GppUnifiedDipole.dipole_shadow_eigenvalue_complex lam hlam]
  ring

/-! ## The Stieltjes average -/

/-- Denominator of the survey average: the Lorentzian spectral weight of a
    slope-`x` survey integrates to `π/(2x)` over the half-line. -/
theorem spectral_weight_integral {x : ℝ} (hx : 0 < x) :
    (∫ lam in Ioi (0 : ℝ), (x ^ 2 + lam ^ 2)⁻¹) = Real.pi / (2 * x) := by
  have hscale : ∀ lam : ℝ, (x ^ 2 + lam ^ 2)⁻¹
      = x⁻¹ * (x⁻¹ * ((1 + (lam / x) ^ 2)⁻¹)) := by
    intro lam
    field_simp
  rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun lam _ => hscale lam))]
  rw [integral_const_mul]
  have h := integral_comp_mul_right_Ioi (fun u => (1 + u ^ 2)⁻¹) (0 : ℝ)
    (b := x⁻¹) (inv_pos.mpr hx)
  simp only [smul_eq_mul, mul_zero] at h
  rw [show (fun lam => x⁻¹ * (1 + (lam / x) ^ 2)⁻¹)
        = (fun lam => x⁻¹ * (1 + (lam * x⁻¹) ^ 2)⁻¹) by
      funext lam; rw [div_eq_mul_inv]]
  rw [integral_const_mul, h, integral_Ioi_inv_one_add_sq]
  simp [Real.arctan_zero]
  field_simp

/-- Numerator kernel integral:
    `∫₀^∞ dλ / ((1+λ²)(x²+λ²)) = π / (2x(x+1))` for `x > 0`. -/
theorem stieltjes_kernel {x : ℝ} (hx : 0 < x) :
    (∫ lam in Ioi (0 : ℝ), ((1 + lam ^ 2) * (x ^ 2 + lam ^ 2))⁻¹)
      = Real.pi / (2 * x * (x + 1)) := by
  rcases eq_or_ne x 1 with rfl | hx1
  · -- x = 1: antiderivative (1/2)(arctan λ + λ/(1+λ²))
    have hderiv : ∀ lam ∈ Ici (0 : ℝ),
        HasDerivAt (fun t => (1 / 2) * (Real.arctan t + t / (1 + t ^ 2)))
          (((1 + lam ^ 2) * (1 + lam ^ 2))⁻¹) lam := by
      intro lam _
      have h1 : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
      have h2 := (hasDerivAt_arctan lam).const_mul (1 / 2 : ℝ)
      have h3 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
          ((1 - lam ^ 2) / (1 + lam ^ 2) ^ 2) lam := by
        have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * lam) lam := by
          simpa using ((hasDerivAt_pow 2 lam).const_add 1)
        have hdiv := (hasDerivAt_id lam).div hden h1
        convert hdiv using 1
        · funext t; simp [Pi.div_apply, div_eq_mul_inv]
        · field_simp
          simp only [id_eq]
          ring
      have h4 := (h2.add (h3.const_mul (1 / 2 : ℝ)))
      convert h4 using 1
      · funext t; simp [Pi.add_apply]; ring
      · field_simp
        ring
    have hint : IntegrableOn (fun lam : ℝ => ((1 + lam ^ 2) * (1 + lam ^ 2))⁻¹)
        (Ioi (0 : ℝ)) := by
      apply Integrable.mono' (μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Ioi 0)) integrable_inv_one_add_sq.integrableOn
      · exact (by fun_prop : Measurable fun lam : ℝ =>
          ((1 + lam ^ 2) * (1 + lam ^ 2))⁻¹).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
        rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) <
          ((1 + lam ^ 2) * (1 + lam ^ 2))⁻¹)]
        gcongr
        nlinarith [sq_nonneg lam]
    have htend : Filter.Tendsto
        (fun t => (1 / 2) * (Real.arctan t + t / (1 + t ^ 2)))
        Filter.atTop (nhds (Real.pi / 4)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => t / (1 + t ^ 2))
          Filter.atTop (nhds 0) := by
        have heq : (fun t : ℝ => t / (1 + t ^ 2))
            = fun t => t⁻¹ / (1 + (t⁻¹) ^ 2) := by
          funext t
          by_cases ht : t = 0
          · simp [ht]
          · field_simp
            ring
        rw [heq]
        have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹)
            Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
        have hdiv := hinv.div (tendsto_const_nhds.add (hinv.pow 2))
          (show (1 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 by norm_num)
        simp only [zero_div] at hdiv
        exact Filter.Tendsto.congr (fun t => by simp [Pi.div_apply]) hdiv
      have harctan : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
        tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
      have h2 := (harctan.add h1).const_mul (1 / 2 : ℝ)
      convert h2 using 1
      simp
      ring
    simp only [one_pow]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [Real.arctan_zero]
    ring
  · -- x ≠ 1: partial fractions
    have hpf : ∀ lam : ℝ, ((1 + lam ^ 2) * (x ^ 2 + lam ^ 2))⁻¹
        = (x ^ 2 - 1)⁻¹ * ((1 + lam ^ 2)⁻¹ - (x ^ 2 + lam ^ 2)⁻¹) := by
      intro lam
      have h1 : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
      have h2 : x ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have h3 : x ^ 2 - 1 ≠ 0 := by
        intro hcon
        apply hx1
        nlinarith [sq_eq_one_iff.mp (by linarith : x ^ 2 = 1), hx]
      field_simp
      ring
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun lam _ => hpf lam)), integral_const_mul]
    have hint1 : IntegrableOn (fun lam : ℝ => (1 + lam ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hint2 : IntegrableOn (fun lam : ℝ => (x ^ 2 + lam ^ 2)⁻¹) (Ioi 0) := by
      apply Integrable.mono' (μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Ioi 0)) (integrable_inv_one_add_sq.integrableOn.const_mul
        (min 1 (x ^ 2))⁻¹)
      · exact (by fun_prop : Measurable fun lam : ℝ =>
          (x ^ 2 + lam ^ 2)⁻¹).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
        have hmax1 : min 1 (x ^ 2) ≤ 1 := min_le_left _ _
        have hmax2 : min 1 (x ^ 2) ≤ x ^ 2 := min_le_right _ _
        rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) <
          (x ^ 2 + lam ^ 2)⁻¹), ← mul_inv]
        gcongr
        have hexp : min 1 (x ^ 2) * (1 + lam ^ 2)
            = min 1 (x ^ 2) + min 1 (x ^ 2) * lam ^ 2 := by ring
        rw [hexp]
        exact add_le_add hmax2 (by
          have h := mul_le_mul_of_nonneg_right hmax1 (sq_nonneg lam)
          simpa using h)
    rw [integral_sub hint1 hint2, integral_Ioi_inv_one_add_sq,
      spectral_weight_integral hx]
    simp [Real.arctan_zero]
    have h3 : x ^ 2 - 1 ≠ 0 := by
      intro hcon
      apply hx1
      nlinarith [sq_eq_one_iff.mp (by linarith : x ^ 2 = 1), hx]
    field_simp
    ring

/-- The survey-averaged shadow enhancement kernel: averaging the physical
    eigenvalue `-2π/(1+λ²)` against the slope-`x` Lorentzian spectral weight
    gives `-2π/(x+1)`. -/
theorem stieltjes_average {x : ℝ} (hx : 0 < x) :
    (∫ lam in Ioi (0 : ℝ), (-2 * Real.pi / (1 + lam ^ 2)) * (x ^ 2 + lam ^ 2)⁻¹)
      / (∫ lam in Ioi (0 : ℝ), (x ^ 2 + lam ^ 2)⁻¹)
      = -2 * Real.pi / (x + 1) := by
  have hnum : (∫ lam in Ioi (0 : ℝ),
        (-2 * Real.pi / (1 + lam ^ 2)) * (x ^ 2 + lam ^ 2)⁻¹)
      = -2 * Real.pi * (Real.pi / (2 * x * (x + 1))) := by
    have hpoint : ∀ lam : ℝ, (-2 * Real.pi / (1 + lam ^ 2)) * (x ^ 2 + lam ^ 2)⁻¹
        = (-2 * Real.pi) * ((1 + lam ^ 2) * (x ^ 2 + lam ^ 2))⁻¹ := by
      intro lam
      field_simp
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun lam _ => hpoint lam)), integral_const_mul,
      stieltjes_kernel hx]
  rw [hnum, spectral_weight_integral hx]
  field_simp

/-! ## Formula A and the discriminant -/

/-- Formula A: the dipole enhancement as a function of source-count slope.
    Missing fraction `exp (-x)` (crease scale) times the averaged
    anti-correlation magnitude `2π/(x+1)`, added to the kinematic dipole. -/
noncomputable def formulaA (x : ℝ) : ℝ :=
  1 + Real.exp (-x) * (2 * Real.pi) / (x + 1)

theorem formulaA_exceeds_one {x : ℝ} (hx : 0 < x) : 1 < formulaA x :=
  GppUnifiedDipole.shadow_enhancement_exceeds_one x (by linarith)

/-- The discriminant slope: Formula A decreases strictly in `x`, with
    derivative `-2π exp (-x) (x + 2) / (x + 1)²`. -/
theorem formulaA_deriv {x : ℝ} (hx : x ≠ -1) :
    deriv formulaA x
      = -2 * Real.pi * Real.exp (-x) * (x + 2) / (x + 1) ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t) * (2 * Real.pi))
      (-Real.exp (-x) * (2 * Real.pi)) x := by
    have := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
    simpa using this.mul_const (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const 1
  have hx1 : x + 1 ≠ 0 := fun h => hx (by linarith)
  have h3 := (h1.div h2 hx1).const_add 1
  have hderiv : deriv formulaA x
      = (-Real.exp (-x) * (2 * Real.pi) * (x + 1)
        - Real.exp (-x) * (2 * Real.pi) * 1) / (x + 1) ^ 2 := h3.deriv
  rw [hderiv]
  field_simp
  ring

theorem formulaA_slope_neg {x : ℝ} (hx : 0 < x) : deriv formulaA x < 0 := by
  rw [formulaA_deriv (fun h => by linarith : x ≠ -1)]
  apply div_neg_of_neg_of_pos
  · have : (0:ℝ) < 2 * Real.pi * Real.exp (-x) * (x + 2) := by
      positivity
    linarith [this]
  · positivity

/-- Every coherent-velocity model (bulk flow, tilted observer,
    Compton–Getting) predicts an enhancement ratio independent of `x`:
    its slope is exactly `0`. The fold mechanism's negative slope is the
    discriminant between the two. -/
theorem coherent_slope_zero (c x : ℝ) : deriv (fun _ : ℝ => c) x = 0 :=
  deriv_const x c

theorem formulaA_strictAntiOn : StrictAntiOn formulaA (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t) * (2 * Real.pi))
          (-Real.exp (-x) * (2 * Real.pi)) x := by
        have := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
        simpa using this.mul_const (2 * Real.pi)
      have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
        simpa using (hasDerivAt_id x).add_const 1
      have hx' : x + 1 ≠ 0 := by
        have : (0:ℝ) < x := hx
        positivity
      have hcont := ((h1.div h2 hx').const_add 1).continuousAt
      rw [show formulaA = fun t : ℝ => 1 + Real.exp (-t) * (2 * Real.pi) / (t + 1)
        from funext fun t => rfl]
      exact hcont.continuousWithinAt)
  · intro x hx
    rw [interior_Ioi] at hx
    exact formulaA_slope_neg hx

end GppDipoleFold
