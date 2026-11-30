import GppVerify.RiemannHypothesis.BNformFourierLower
import GppVerify.RiemannHypothesis.KineticSymbolUpper

/-!
# Upper bound for the kinetic form

For a real test function `g` the kinetic form is `E(g) = (1/2π) ∫ ‖ĝ(1/2 + ir)‖² a(r) dr`,
`a = kineticSymbol`. This file proves

  `E(g) ≤ ‖g‖² · (log(1 + ‖g′‖/‖g‖) + A₀)`,   `A₀ = 8 + γ + π/2 + 3 log 2`,

(`‖g‖² = autocorr g 0`, `‖g′‖² = autocorr (deriv g) 0`) with no Jensen inequality: a pointwise tangent-line
bound for `log` and a pointwise AM–GM bound for `|r|`, together with Plancherel for `g` and `g′`
(`hline_plancherel`) and the derivative identity `‖ĝ′(r)‖ = |r| ‖ĝ(r)‖`.

No hypothesis beyond `IsTestFunction g`; no sorry, no axiom; no zero of `ζ`.
-/

open MeasureTheory Complex SchwartzMap FourierTransform Set
open GppMeyerSpectralWeil GppExplicitFormulaE1 GppArchimedeanId GppArchimedeanFrequencySplit
open GppArithmeticReflection
open scoped ContDiff

noncomputable section

namespace GppKineticUpper

theorem re_digamma_zq_eq_aux (r : ℝ) :
    (Complex.digamma (zq r)).re = GppKinetic.kineticSymbol r +
      (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re := GppBNformFourier.re_digamma_zq_eq r

theorem isTestFunction_deriv {g : ℝ → ℝ} (hg : IsTestFunction g) : IsTestFunction (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.1 hg.1).2, hg.2.deriv⟩

/-- `hline g r` is the Fourier transform of `g` (as a complex function) at `−r/(2π)`. -/
theorem hline_eq_fourier_fun {g : ℝ → ℝ} (hg : IsTestFunction g) (r : ℝ) :
    hline g r = 𝓕 (fun x : ℝ => (g x : ℂ)) (-r / (2 * Real.pi)) := by
  rw [hline_eq_fourier hg, SchwartzMap.fourier_coe]
  have hfun : ⇑(shiftedSchwartz hg (1 / 2)) = fun x : ℝ => (g x : ℂ) :=
    funext (GppBNformFourier.shiftedSchwartz_half_apply hg)
  rw [hfun]

/-- **`‖ĝ′(r)‖ = |r| ‖ĝ(r)‖`.** -/
theorem norm_hline_deriv {g : ℝ → ℝ} (hg : IsTestFunction g) (r : ℝ) :
    ‖hline (deriv g) r‖ = |r| * ‖hline g r‖ := by
  have hgc : Continuous g := hg.1.continuous
  have hf : Integrable (fun x : ℝ => (g x : ℂ)) :=
    (Complex.continuous_ofReal.comp hgc).integrable_of_hasCompactSupport
      (hg.2.comp_left Complex.ofReal_zero)
  have hdiff : Differentiable ℝ (fun x : ℝ => (g x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (hg.1.differentiable (by simp))
  have hderiv : deriv (fun x : ℝ => (g x : ℂ)) = fun x => ((deriv g x : ℝ) : ℂ) := by
    funext x
    exact ((hg.1.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv
  have hdi : Integrable (deriv (fun x : ℝ => (g x : ℂ))) := by
    rw [hderiv]
    exact (Complex.continuous_ofReal.comp (isTestFunction_deriv hg).1.continuous
      ).integrable_of_hasCompactSupport ((isTestFunction_deriv hg).2.comp_left Complex.ofReal_zero)
  have h1 := congrFun (Real.fourier_deriv hf hdiff hdi) (-r / (2 * Real.pi))
  rw [hderiv] at h1
  rw [hline_eq_fourier_fun (isTestFunction_deriv hg), h1, hline_eq_fourier_fun hg]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [norm_smul]
  have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_mul, h2, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  field_simp


/-- `A₀ = 8 + γ + π/2 + 3 log 2`, the constant of `kineticSymbol_upper`. -/
def A0 : ℝ := 8 + Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2

/-- Tangent-line bound: `log(1 + x) ≤ log(1 + t) + (x − t)/(1 + t)` for `x ≥ 0`, `t > 0`. -/
theorem log_one_add_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    Real.log (1 + x) ≤ Real.log (1 + t) + (x - t) / (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + x := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at this
  have e : (1 + x) / (1 + t) - 1 = (x - t) / (1 + t) := by field_simp; ring
  linarith

/-- AM–GM: `|r| ≤ (r²/t + t)/2` for `t > 0`. -/
theorem abs_le_amgm (r : ℝ) {t : ℝ} (ht : 0 < t) : |r| ≤ (r ^ 2 / t + t) / 2 := by
  have h : 0 ≤ (|r| - t) ^ 2 := sq_nonneg _
  have e : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  rw [div_add' _ _ _ ht.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_abs r]

/-- **Upper bound for the kinetic form.** If `‖g′‖² ≤ t² ‖g‖²` with `t > 0`, then

`(1/2π) ∫ ‖ĝ(r)‖² a(r) dr ≤ ‖g‖² (log(1 + t) + A₀)`. -/
theorem kineticForm_le {g : ℝ → ℝ} (hg : IsTestFunction g) {t : ℝ} (ht : 0 < t)
    (hbd : autocorr (deriv g) 0 ≤ t ^ 2 * autocorr g 0) :
    (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r ≤
      autocorr g 0 * (Real.log (1 + t) + A0) := by
  set A := autocorr g 0 with hA
  set A' := autocorr (deriv g) 0 with hA'
  have hdt := isTestFunction_deriv hg
  have hint1 : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2) := integrable_sq hg
  have hint2 : Integrable (fun r : ℝ => r ^ 2 * ‖hline g r‖ ^ 2) := by
    refine (integrable_sq hdt).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [norm_hline_deriv hg r, mul_pow, sq_abs]
  have hW : ∫ r : ℝ, ‖hline g r‖ ^ 2 = 2 * Real.pi * A := integral_sq hg
  have hW' : ∫ r : ℝ, r ^ 2 * ‖hline g r‖ ^ 2 = 2 * Real.pi * A' := by
    rw [← integral_sq hdt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [norm_hline_deriv hg r, mul_pow, sq_abs]
  -- integrability of the kinetic integrand
  have hkin : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r) := by
    have h1 := integrable_sq_mul_re hg
    have h2 := hint1.mul_const (Complex.digamma (((1 / 4 : ℝ)) : ℂ)).re
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun r => ?_)
    have := re_digamma_zq_eq_aux r
    simp only [Pi.sub_apply]
    rw [this]; ring
  set α : ℝ := Real.log (1 + t) + A0 - t / (2 * (1 + t)) with hα
  set β : ℝ := 1 / (2 * t * (1 + t)) with hβ
  have hpt : ∀ r : ℝ, ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r ≤
      α * ‖hline g r‖ ^ 2 + β * (r ^ 2 * ‖hline g r‖ ^ 2) := by
    intro r
    have hw : 0 ≤ ‖hline g r‖ ^ 2 := sq_nonneg _
    have h1 := GppKinetic.kineticSymbol_upper r
    have h2 := log_one_add_le (abs_nonneg r) ht
    have h3 := abs_le_amgm r ht
    have h4 : (|r| - t) / (1 + t) ≤ ((r ^ 2 / t + t) / 2 - t) / (1 + t) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have e : ((r ^ 2 / t + t) / 2 - t) / (1 + t) = β * r ^ 2 - t / (2 * (1 + t)) := by
      rw [hβ]; field_simp; ring
    have hsym : GppKinetic.kineticSymbol r ≤ α + β * r ^ 2 := by
      have hA0 : A0 = 8 + Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2 := rfl
      rw [hα, hA0]; linarith
    calc ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r ≤ ‖hline g r‖ ^ 2 * (α + β * r ^ 2) :=
          mul_le_mul_of_nonneg_left hsym hw
      _ = α * ‖hline g r‖ ^ 2 + β * (r ^ 2 * ‖hline g r‖ ^ 2) := by ring
  have hgi : Integrable (fun r : ℝ => α * ‖hline g r‖ ^ 2 + β * (r ^ 2 * ‖hline g r‖ ^ 2)) :=
    (hint1.const_mul α).add (hint2.const_mul β)
  have hle := integral_mono hkin hgi hpt
  rw [integral_add (hint1.const_mul α) (hint2.const_mul β), integral_const_mul, integral_const_mul,
    hW, hW'] at hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkey : α * (2 * Real.pi * A) + β * (2 * Real.pi * A') ≤
      2 * Real.pi * (A * (Real.log (1 + t) + A0)) := by
    have hb : β * A' ≤ β * (t ^ 2 * A) := mul_le_mul_of_nonneg_left hbd (by rw [hβ]; positivity)
    have hc : β * (t ^ 2 * A) = t / (2 * (1 + t)) * A := by rw [hβ]; field_simp
    have hd : α * (2 * Real.pi * A) + β * (2 * Real.pi * A') =
        2 * Real.pi * (α * A + β * A') := by ring
    rw [hd]
    have : α * A + β * A' ≤ A * (Real.log (1 + t) + A0) := by
      have : α * A + β * (t ^ 2 * A) = A * (Real.log (1 + t) + A0) := by
        rw [hc, hα]; ring
      linarith
    nlinarith
  have h2pi : 0 < 1 / (2 * Real.pi) := by positivity
  calc (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline g r‖ ^ 2 * GppKinetic.kineticSymbol r
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * (A * (Real.log (1 + t) + A0))) :=
        mul_le_mul_of_nonneg_left (hle.trans hkey) h2pi.le
    _ = A * (Real.log (1 + t) + A0) := by field_simp

end GppKineticUpper

#print axioms GppKineticUpper.norm_hline_deriv
#print axioms GppKineticUpper.kineticForm_le
