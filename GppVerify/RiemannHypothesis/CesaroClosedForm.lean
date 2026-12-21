import GppVerify.RiemannHypothesis.CesaroMeanDivergence
import GppVerify.RiemannHypothesis.RHProofStructure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Corrected Cesàro integral: closed form (Touchstone T2, exact real scope)

For real `σ` and `R > 0`, the Haar-measure Cesàro numerator

  `I_R(σ) = ∫_{1/R}^{R} t^{2σ-1} d×t = ∫_{1/R}^{R} t^{2σ-2} dt`

has the closed form `(R^{2σ-1} - R^{-(2σ-1)}) / (2σ-1)` for `σ ≠ 1/2`,
and equals `2 log R` at `σ = 1/2`.  The ratio statements were already in
the tree (`GppCesaroMean.tendsto_cesaro_mean_atTop_of_ne`: ratio `→ ∞`
for `σ ≠ 1/2`; `GppRHProofStructure.born_rule_cesaro`: ratio `= 1` at
`σ = 1/2`); they are packaged here against the named integral so T2 is
one citable statement.  The genuinely new content is the closed form.
-/

namespace GppCesaroClosedForm

open Filter

/-- The Cesàro numerator `I_R(σ) = ∫_{1/R}^{R} t^{2σ-2} dt`
    (i.e. `∫ t^{2σ-1} d×t` against Haar measure `d×t = dt/t`). -/
noncomputable def cesaroIntegral (σ R : ℝ) : ℝ :=
  ∫ r in (1 / R)..R, r ^ (2 * σ - 2)

/-- **Closed form off the critical line.** For `σ ≠ 1/2`, `R > 0`:
    `I_R(σ) = (R^{2σ-1} - R^{-(2σ-1)}) / (2σ-1)`. -/
theorem cesaroIntegral_eq_of_ne {σ R : ℝ} (hσ : σ ≠ 1 / 2) (hR : 0 < R) :
    cesaroIntegral σ R = (R ^ (2 * σ - 1) - R ^ (-(2 * σ - 1))) / (2 * σ - 1) := by
  have hcne : (2 : ℝ) * σ - 1 ≠ 0 := fun h => hσ (by linarith)
  have hrne : (2 : ℝ) * σ - 2 ≠ -1 := fun h => hcne (by linarith)
  have hRinv : (0 : ℝ) < 1 / R := by positivity
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 / R) R := Set.notMem_uIcc_of_lt hRinv hR
  unfold cesaroIntegral
  rw [integral_rpow (Or.inr ⟨hrne, h0⟩),
    show (2 * σ - 2 + 1 : ℝ) = 2 * σ - 1 by ring,
    show (1 / R : ℝ) = R⁻¹ by rw [one_div],
    Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]

/-- **Closed form on the critical line.** `I_R(1/2) = 2 log R` for `R > 0`. -/
theorem cesaroIntegral_half {R : ℝ} (hR : 0 < R) :
    cesaroIntegral (1 / 2) R = 2 * Real.log R := by
  have hpow : (fun r : ℝ => r ^ (2 * ((1 : ℝ) / 2) - 2)) = (fun r : ℝ => r⁻¹) := by
    funext r
    norm_num
    exact Real.rpow_neg_one r
  unfold cesaroIntegral
  rw [hpow, integral_inv_of_pos (by positivity : (0 : ℝ) < 1 / R) hR,
    show R / (1 / R) = R * R by field_simp,
    Real.log_mul hR.ne' hR.ne']
  ring

/-- Ratio closed form off the critical line, `R > 1`. -/
theorem cesaroIntegral_div_eq_of_ne {σ R : ℝ} (hσ : σ ≠ 1 / 2) (hR : 1 < R) :
    cesaroIntegral σ R / (2 * Real.log R)
      = (R ^ (2 * σ - 1) - R ^ (-(2 * σ - 1))) / ((2 * σ - 1) * (2 * Real.log R)) := by
  rw [cesaroIntegral_eq_of_ne hσ (lt_trans one_pos hR), div_div]

/-- **Ratio diverges off the critical line** (packaging of
    `GppCesaroMean.tendsto_cesaro_mean_atTop_of_ne`). -/
theorem tendsto_cesaroIntegral_div_atTop_of_ne {σ : ℝ} (hσ : σ ≠ 1 / 2) :
    Tendsto (fun R : ℝ => cesaroIntegral σ R / (2 * Real.log R)) atTop atTop :=
  GppCesaroMean.tendsto_cesaro_mean_atTop_of_ne hσ

/-- **Ratio is exactly `1` on the critical line**, every `R > 1`. -/
theorem cesaroIntegral_half_div {R : ℝ} (hR : 1 < R) :
    cesaroIntegral (1 / 2) R / (2 * Real.log R) = 1 := by
  rw [cesaroIntegral_half (lt_trans one_pos hR)]
  exact div_self (mul_ne_zero two_ne_zero (Real.log_pos hR).ne')

end GppCesaroClosedForm

#print axioms GppCesaroClosedForm.cesaroIntegral_eq_of_ne
#print axioms GppCesaroClosedForm.cesaroIntegral_half
#print axioms GppCesaroClosedForm.tendsto_cesaroIntegral_div_atTop_of_ne
#print axioms GppCesaroClosedForm.cesaroIntegral_half_div
