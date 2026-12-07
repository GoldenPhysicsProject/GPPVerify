/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.WeilSupportLadder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Fourier transform of `e^{-|u|}`

`cauchy_one_fourier`: `∫ e^{-|u|} e^{iτu} du = 2/(1 + τ²)`. This is the complex form of the
in-tree cosine integral `GppWeilLadder.integral_exp_neg_abs_mul_cos` at `ε = 1`: the cosine part
is that lemma, and the sine part vanishes because the integrand is odd
(`integral_exp_neg_abs_mul_sin`). `integrable_exp_neg_abs` supplies the integrability needed to
split the complex integral into real and imaginary parts.
-/

open MeasureTheory Set Real

namespace GppCauchyFourier

lemma integrable_exp_neg_abs : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp [abs_of_pos (show (0:ℝ) < u from hu)]
  have h2 : Integrable (Set.indicator (Ioi 0) (fun u : ℝ => Real.exp (-|u|))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 h1
  have h3 := h2.add h2.comp_neg
  have hne : ∀ᵐ u : ℝ, u ≠ 0 :=
    (MeasureTheory.ae_iff).2 (by simp)
  refine h3.congr ?_
  filter_upwards [hne] with u hu
  rcases lt_or_gt_of_ne hu with h | h
  · have h' : -u ∈ Ioi (0:ℝ) := by simp [h]
    have h'' : u ∉ Ioi (0:ℝ) := by simp [h.le]
    simp only [Pi.add_apply, Set.indicator_of_notMem h'', Set.indicator_of_mem h', abs_neg,
      abs_of_neg h]
    simp
  · have h' : -u ∉ Ioi (0:ℝ) := by simp [h.le]
    have h'' : u ∈ Ioi (0:ℝ) := h
    simp only [Pi.add_apply, Set.indicator_of_notMem h', Set.indicator_of_mem h'', abs_of_pos h]
    simp


lemma integral_exp_neg_abs_mul_sin (τ : ℝ) : ∫ u : ℝ, Real.exp (-|u|) * Real.sin (τ * u) = 0 := by
  have h := integral_neg_eq_self (μ := volume) (fun u : ℝ => Real.exp (-|u|) * Real.sin (τ * u))
  simp only [abs_neg, mul_neg, Real.sin_neg] at h
  rw [integral_neg] at h
  linarith

/-- `∫ e^{-|u|} e^{iτu} du = 2/(1+τ²)`. -/
theorem cauchy_one_fourier (τ : ℝ) :
    ∫ u : ℝ, (Real.exp (-|u|) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ((2 / (1 + τ ^ 2) : ℝ) : ℂ) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → (∀ u, |f u| ≤ 1) →
      Integrable (fun u : ℝ => Real.exp (-|u|) * f u) := by
    intro f hf hb
    refine integrable_exp_neg_abs.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := hb u
    rw [Real.norm_eq_abs]
    nlinarith [Real.exp_pos (-|u|)]
  have hc : Integrable (fun u : ℝ => Real.exp (-|u|) * Real.cos (τ * u)) :=
    hint _ (by fun_prop) (fun u => Real.abs_cos_le_one _)
  have hs : Integrable (fun u : ℝ => Real.exp (-|u|) * Real.sin (τ * u)) :=
    hint _ (by fun_prop) (fun u => Real.abs_sin_le_one _)
  have e : ∀ u : ℝ, (Real.exp (-|u|) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-|u|) * Real.cos (τ * u) : ℝ) : ℂ) +
        ((Real.exp (-|u|) * Real.sin (τ * u) : ℝ) : ℂ) * Complex.I := by
    intro u
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [e]
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_exp_neg_abs_mul_sin]
  have h := GppWeilLadder.integral_exp_neg_abs_mul_cos one_pos τ
  simp only [neg_mul, one_mul] at h
  rw [h]
  push_cast; ring

end GppCauchyFourier

#print axioms GppCauchyFourier.cauchy_one_fourier
