/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.Analysis.SelfDualFixedLocus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian self-dual centre

Trunk span 2 of the formalization pipeline (Daniel, 2026-12-11: Euclidean
trunk first; self-dual measure and Gaussian structure at its base), building
on the Cauchy-kernel semigroup (#783, `CauchyKernelConvolution`) and the
digamma convolution (#784, `DigammaCauchyConvolution`), and on trunk span 1
(`SelfDualFixedLocus`).

The Gaussian family `gauss b x = exp (-π b x²)`, `Re b > 0`, is carried by the
Fourier transform to itself with the width inverted, `b ↦ 1 / b`
(`fourier_gauss`, from Mathlib's `fourier_gaussian_pi`). The width inversion
is the same involution shape as the shadow map of span 1, read on the
log-width coordinate: `log (1 / b) = -log b`, centred at `log b = 0`. Its
fixed point in the family is `b = 1` (`width_fixed_iff`), and there the
Gaussian is a fixed point of the Fourier transform itself
(`fourier_gauss_one`): `𝓕 (gauss 1) = gauss 1`, with total mass one
(`integral_gauss_one`). The Gaussian at the centre is the self-dual measure
of the trunk: invariant under the involution, normalized, positive, even.
-/

open Complex MeasureTheory Real

open scoped FourierTransform

namespace GppGaussianCentre

/-- The Gaussian family at width parameter `b`: `gauss b x = exp (-π b x²)`. -/
noncomputable def gauss (b : ℂ) (x : ℝ) : ℂ := cexp (-π * b * x ^ 2)

/-- The Fourier transform inverts the Gaussian width: `𝓕 (gauss b)` is
`b ^ (-1/2)` times `gauss (1 / b)`. -/
theorem fourier_gauss {b : ℂ} (hb : 0 < b.re) :
    𝓕 (gauss b) = fun t : ℝ => 1 / b ^ (1 / 2 : ℂ) * gauss (1 / b) t := by
  have h := fourier_gaussian_pi hb
  rw [show gauss b = fun x : ℝ => cexp (-π * b * x ^ 2) from rfl, h]
  funext t
  have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hb
  simp [gauss, hb0]
  ring_nf

/-- **The Gaussian at the centre is a Fourier fixed point:**
`𝓕 (gauss 1) = gauss 1`. -/
theorem fourier_gauss_one : 𝓕 (gauss 1) = gauss 1 := by
  rw [fourier_gauss (by norm_num)]
  funext t
  simp [gauss]

/-- The width inversion `b ↦ 1 / b` on positive real widths has the unique
fixed point `b = 1`: the centre of the family. -/
theorem width_fixed_iff {b : ℝ} (hb : 0 < b) : 1 / b = b ↔ b = 1 := by
  constructor
  · intro h
    have h2 : b ^ 2 = 1 := by
      field_simp at h
      nlinarith [h]
    nlinarith [sq_nonneg (b - 1), hb, h2]
  · intro h
    rw [h]; norm_num

/-- On the log-width coordinate the width inversion is negation — the span-1
shadow involution at `d = 0`, centred at `log b = 0`. -/
theorem log_width_inversion {b : ℝ} (_hb : 0 < b) :
    Real.log (1 / b) = GppSelfDual.shadow 0 (Real.log b) := by
  simp [GppSelfDual.shadow, Real.log_inv]

/-- The centred Gaussian has total mass one: `∫ x, gauss 1 x = 1`. -/
theorem integral_gauss_one : ∫ x : ℝ, gauss 1 x = 1 := by
  have h : ∫ x : ℝ, Real.exp (-π * x ^ 2) = 1 := by
    have := integral_gaussian π
    rw [div_self Real.pi_ne_zero, Real.sqrt_one] at this
    convert this using 2 with x
  have h2 : (∫ x : ℝ, gauss 1 x) = ((∫ x : ℝ, Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
    calc (∫ x : ℝ, gauss 1 x)
        = ∫ x : ℝ, ((Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
          apply integral_congr_ae
          filter_upwards with x
          simp [gauss, Complex.ofReal_exp]
      _ = ((∫ x : ℝ, Real.exp (-π * x ^ 2) : ℝ) : ℂ) := integral_ofReal
  rw [h2, h]
  norm_num

/-- The centred Gaussian is positive: its real part is everywhere positive. -/
theorem gauss_one_re_pos (x : ℝ) : 0 < (gauss 1 x).re := by
  have h : gauss 1 x = ((Real.exp (-π * x ^ 2) : ℝ) : ℂ) := by
    simp [gauss, Complex.ofReal_exp]
  rw [h]
  simp only [Complex.ofReal_re]
  exact Real.exp_pos _

/-- The centred Gaussian is even. -/
theorem gauss_one_even : Function.Even (gauss 1) := by
  intro x
  simp [gauss]

end GppGaussianCentre

#print axioms GppGaussianCentre.fourier_gauss
#print axioms GppGaussianCentre.fourier_gauss_one
#print axioms GppGaussianCentre.width_fixed_iff
#print axioms GppGaussianCentre.log_width_inversion
#print axioms GppGaussianCentre.integral_gauss_one
