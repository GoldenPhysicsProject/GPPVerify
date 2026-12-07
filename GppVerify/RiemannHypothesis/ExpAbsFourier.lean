/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.CauchyKernelConvolution
import GppVerify.RiemannHypothesis.CauchyOneFourier

/-!
# The Fourier transform of `e^{-ε|u|}`, and of the fold weight `e^{-|u|/2}`

`exp_abs_fourier`: for every `ε > 0`, `∫ e^{-ε|u|} e^{iτu} du = 2ε/(ε² + τ²)`. This generalizes
`GppCauchyFourier.cauchy_one_fourier` (the case `ε = 1`) to all widths, from the in-tree cosine
integral `GppWeilLadder.integral_exp_neg_abs_mul_cos`; the sine part vanishes by oddness.

`fold_fourier`: the case `ε = ½` is the fold weight of `GppEdgeLineFold` (`e^{-|u|/2}`), and its
Fourier transform is the Cauchy kernel, `∫ e^{-|u|/2} e^{iτu} du = 2π κ_{1/2}(τ) = 1/(¼ + τ²)`.
So the fold acts on frequency space as Poisson smoothing by `κ_{1/2}` — the input to the archimedean
half of the `e_corr` assembly, together with `GppDigammaCauchy.conv_rhoBar`.
-/

open MeasureTheory Set Real GppCauchyConvolution

namespace GppExpAbsFourier

lemma integrable_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ => Real.exp (-ε * |u|)) := by
  have h := (GppCauchyFourier.integrable_exp_neg_abs).comp_mul_left' (g := fun u : ℝ => Real.exp (-|u|)) hε.ne'
  refine h.congr (ae_of_all _ fun u => ?_)
  simp [abs_mul, abs_of_pos hε]


lemma integral_exp_neg_mul_abs_mul_sin (ε τ : ℝ) :
    ∫ u : ℝ, Real.exp (-ε * |u|) * Real.sin (τ * u) = 0 := by
  have h := integral_neg_eq_self (μ := volume) (fun u : ℝ => Real.exp (-ε * |u|) * Real.sin (τ * u))
  simp only [abs_neg, mul_neg, Real.sin_neg] at h
  rw [integral_neg] at h
  linarith

/-- **The Fourier transform of `e^{-ε|u|}`**: `∫ e^{-ε|u|} e^{iτu} du = 2ε/(ε² + τ²)`. -/
theorem exp_abs_fourier {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    ∫ u : ℝ, (Real.exp (-ε * |u|) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ((2 * ε / (ε ^ 2 + τ ^ 2) : ℝ) : ℂ) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → (∀ u, |f u| ≤ 1) →
      Integrable (fun u : ℝ => Real.exp (-ε * |u|) * f u) := by
    intro f hf hb
    refine (integrable_exp_neg_mul_abs hε).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := hb u
    rw [Real.norm_eq_abs]
    nlinarith [Real.exp_pos (-ε * |u|)]
  have hc : Integrable (fun u : ℝ => Real.exp (-ε * |u|) * Real.cos (τ * u)) :=
    hint _ (by fun_prop) (fun u => Real.abs_cos_le_one _)
  have hs : Integrable (fun u : ℝ => Real.exp (-ε * |u|) * Real.sin (τ * u)) :=
    hint _ (by fun_prop) (fun u => Real.abs_sin_le_one _)
  have e : ∀ u : ℝ, (Real.exp (-ε * |u|) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-ε * |u|) * Real.cos (τ * u) : ℝ) : ℂ) +
        ((Real.exp (-ε * |u|) * Real.sin (τ * u) : ℝ) : ℂ) * Complex.I := by
    intro u
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [e]
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_exp_neg_mul_abs_mul_sin, GppWeilLadder.integral_exp_neg_abs_mul_cos hε τ]
  push_cast; ring

/-- **The fold weight's Fourier transform is the Cauchy kernel.** `∫ e^{-|u|/2} e^{iτu} du = 2π κ_{1/2}(τ)`
(`= 1/(¼ + τ²)`). -/
theorem fold_fourier (τ : ℝ) :
    ∫ u : ℝ, (Real.exp (-|u| / 2) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ((2 * π * kappa (1 / 2) τ : ℝ) : ℂ) := by
  have h := exp_abs_fourier (ε := 1 / 2) (by norm_num) τ
  have e : ∀ u : ℝ, Real.exp (-|u| / 2) = Real.exp (-(1 / 2 : ℝ) * |u|) := fun u => by
    congr 1; ring
  simp_rw [e]
  rw [h]
  congr 1
  unfold kappa
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : ((1 / 2 : ℝ) ^ 2 + τ ^ 2) ≠ 0 := by positivity
  field_simp

end GppExpAbsFourier

#print axioms GppExpAbsFourier.exp_abs_fourier
#print axioms GppExpAbsFourier.fold_fourier
