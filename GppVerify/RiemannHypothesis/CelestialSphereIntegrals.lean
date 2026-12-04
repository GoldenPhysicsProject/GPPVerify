/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals on the celestial sphere: the Dirichlet integral and the Fubini–Study weights

Three exact integral identities used by the celestial three-point computation, stated in the form
Mathlib supports (`Complex.betaIntegral`, Gamma functions, Haar radial integration on `ℂ`):

* `dirichlet_integral`: `∫₀^w x^(Δ₁-1) (w-x)^(Δ₂-1) dx = w^(Δ₁+Δ₂-1) B(Δ₁,Δ₂)`, the energy
  integral left after the delta function `δ(ω₁+ω₂-ω₃)` has been used.
* `integral_Ioi_rpow_mul_rpow_neg_eq_gamma`: `∫₀^∞ u^a (1+u)^(-b) du = Γ(a+1)Γ(b-a-1)/Γ(b)` for
  `a > -1`, `b > a+1`.
* `integral_complex_norm_rpow_mul`: `∫_ℂ |z|^(2a) (1+|z|²)^(-b) d²z = π Γ(a+1)Γ(b-a-1)/Γ(b)`;
  with `a = 0`, `b = 2` this is `fubiniStudy_volume`: the Fubini–Study measure
  `d²z/(1+|z|²)²` gives `CP¹` total volume `π`.

Source: the repaired celestial source (three-point and Fubini–Study appendix), restated with
Mathlib normalisations.
-/

open Complex MeasureTheory Set Real

namespace GppCelestialSphere

/-- The Dirichlet integral: the energy integrals reduce to the beta function. -/
theorem dirichlet_integral (Δ₁ Δ₂ : ℂ) {w : ℝ} (hw : 0 < w) :
    ∫ x in (0 : ℝ)..w, (x : ℂ) ^ (Δ₁ - 1) * ((w : ℂ) - x) ^ (Δ₂ - 1) =
      (w : ℂ) ^ (Δ₁ + Δ₂ - 1) * betaIntegral Δ₁ Δ₂ :=
  Complex.betaIntegral_scaled Δ₁ Δ₂ hw

/-- Half-line form of the beta integral via `u = x/(1-x)`. -/
theorem integral_Ioi_rpow_mul_rpow_neg (a b : ℝ) :
    ((∫ u in Ioi (0 : ℝ), u ^ a * (1 + u) ^ (-b) : ℝ) : ℂ) =
      betaIntegral ((a + 1 : ℝ) : ℂ) ((b - a - 1 : ℝ) : ℂ) := by
  have hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x / (1 - x))
      (1 / (1 - x) ^ 2) (Ioo (0 : ℝ) 1) x := by
    intro x hx
    have h1x : (1 - x) ≠ 0 := by linarith [hx.2]
    have := ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) h1x)
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp
  have hinj : InjOn (fun x : ℝ => x / (1 - x)) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
    have hy1 : (1 - y) ≠ 0 := by linarith [hy.2]
    simp only at hxy
    field_simp at hxy
    linarith
  have himg : (fun x : ℝ => x / (1 - x)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hx.1 (by linarith [hx.2])
    · intro hu
      have hu' : 0 < u := hu
      have h1 : (0 : ℝ) < 1 + u := by linarith
      refine ⟨u / (1 + u), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one h1]; linarith
      · have : (1 + u) ≠ 0 := h1.ne'
        have h2 : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp; ring
        simp only [h2]
        field_simp
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf hinj
    (fun u : ℝ => u ^ a * (1 + u) ^ (-b))
  rw [himg] at key
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, |1 / (1 - x) ^ 2| •
      ((fun u : ℝ => u ^ a * (1 + u) ^ (-b)) (x / (1 - x))) = x ^ a * (1 - x) ^ (b - a - 2) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.div_rpow hx0.le h1x.le,
      show 1 + x / (1 - x) = (1 - x)⁻¹ by field_simp; ring, Real.inv_rpow h1x.le,
      ← Real.rpow_neg h1x.le, neg_neg]
    have e : (1 - x) ^ (b - a - 2) = (1 - x) ^ b / (1 - x) ^ a / (1 - x) ^ 2 := by
      rw [Real.rpow_sub h1x, Real.rpow_sub h1x, Real.rpow_two]
    rw [e]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hpt] at key
  rw [key, betaIntegral, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hx
  have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
  push_cast
  ring_nf

/-- The half-line integral in terms of Gamma: `∫₀^∞ u^a (1+u)^(-b) du = Γ(a+1) Γ(b-a-1) / Γ(b)`. -/
theorem integral_Ioi_rpow_mul_rpow_neg_eq_gamma {a b : ℝ} (ha : -1 < a) (hb : a + 1 < b) :
    ∫ u in Ioi (0 : ℝ), u ^ a * (1 + u) ^ (-b) =
      Real.Gamma (a + 1) * Real.Gamma (b - a - 1) / Real.Gamma b := by
  have hs : 0 < (((a + 1 : ℝ)) : ℂ).re := by simp; linarith
  have ht : 0 < (((b - a - 1 : ℝ)) : ℂ).re := by simp; linarith
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have hsum : (((a + 1 : ℝ)) : ℂ) + (((b - a - 1 : ℝ)) : ℂ) = (b : ℂ) := by push_cast; ring
  rw [hsum] at h
  have hb0 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos (by linarith)
  apply Complex.ofReal_injective
  rw [integral_Ioi_rpow_mul_rpow_neg]
  have hG : Complex.Gamma (b : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact_mod_cast hb0.ne'
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  rw [eq_div_iff (by exact_mod_cast hb0.ne')]
  rw [mul_comm]
  exact h.symm

/-- Substitution `u = r²` on the half line: `∫ 2r · g(r²) dr = ∫ g(u) du`. -/
theorem integral_two_mul_comp_sq' (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), (2 * r) * g (r ^ 2) = ∫ u in Ioi (0 : ℝ), g u := by
  have h := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [abs_two, Real.rpow_two, smul_eq_mul]
  norm_num

/-- **Power-weighted Fubini–Study integral.** On `ℂ = CP¹ ∖ {∞}` with `dμ_FS = d²z/(1+|z|²)²`,
`∫ |z|^(2a) / (1+|z|²)^b d²z = π · Γ(a+1) Γ(b-a-1) / Γ(b)` for `a > -1`, `b > a+1`
This is the fibre integral of the three-point computation: the exponent `b - a - 1` is the
Mellin variable left over after the radial substitution `u = r²`. -/
theorem integral_complex_norm_rpow_mul {a b : ℝ} (ha : -1 < a) (hb : a + 1 < b) :
    ∫ z : ℂ, ‖z‖ ^ (2 * a) * (1 + ‖z‖ ^ 2) ^ (-b) =
      π * (Real.Gamma (a + 1) * Real.Gamma (b - a - 1) / Real.Gamma b) := by
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => r ^ (2 * a) * (1 + r ^ 2) ^ (-b))]
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hvol : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = π := by
    rw [measureReal_def, Complex.volume_ball]
    simp [NNReal.coe_real_pi]
  rw [hfin, hvol, ← integral_Ioi_rpow_mul_rpow_neg_eq_gamma ha hb,
    ← integral_two_mul_comp_sq' (fun u : ℝ => u ^ a * (1 + u) ^ (-b))]
  have : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (y ^ (2 * a) * (1 + y ^ 2) ^ (-b)) =
      ∫ r in Ioi (0 : ℝ), (1 / 2 : ℝ) * ((2 * r) * ((r ^ 2) ^ a * (1 + r ^ 2) ^ (-b))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    have : (r ^ 2) ^ a = r ^ (2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    simp only [smul_eq_mul, this]
    ring
  rw [this, integral_const_mul]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The Fubini–Study volume of `CP¹` is `π`: `∫ d²z / (1+|z|²)² = π`. -/
theorem fubiniStudy_volume : ∫ z : ℂ, (1 + ‖z‖ ^ 2) ^ (-(2 : ℝ)) = π := by
  have h := integral_complex_norm_rpow_mul (a := 0) (b := 2) (by norm_num) (by norm_num)
  simp only [mul_zero, Real.rpow_zero, one_mul, zero_add] at h
  rw [h]
  norm_num [Real.Gamma_one, Real.Gamma_two]

end GppCelestialSphere
