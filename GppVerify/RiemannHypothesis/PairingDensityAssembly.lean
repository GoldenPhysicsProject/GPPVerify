/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PairingDensityTwoMoments
import GppVerify.RiemannHypothesis.PairingDensityGreen

/-!
# Density with both moments killed, part C: the assembly

Let `D` be a measurable weight of polynomial growth and `L > 0`. This module proves

* `density_annihilator_two_moments`: if `∫ D ‖f̂‖² = 0` for every real test function `f` supported in
  `[−L/2, L/2]` with `f̂(1) = 0` and `f̂(0) = 0`, then `∫ D Re φ̂ = 0` for every **even** real test
  function `φ` supported in `[−L'', L'']`, `L'' < L`, with `∫ φ(x) cosh(x/2) dx = 0` and
  `∫ φ(x) x sinh(x/2) dx = 0`.

So on the class `PoleKilled` (both moments killed) the annihilator of the pairing is at most
spanned by the two functionals `φ ↦ ∫ φ cosh(x/2)` and `φ ↦ ∫ φ x sinh(x/2)`: codimension two.
The autocorrelations `autocorr f` are even, which is the case the explicit formula uses.

## Proof

* `PairingDensityGreen.exists_antiderivative4` writes such a `φ` as `(∂² − ¼)² ψ` with `ψ` a test
  function on `[−L'', L'']`: the four moments `∫ φ e^{±y/2}`, `∫ φ y e^{±y/2}` vanish because `φ` is
  even (`cosh`, `y cosh` against an even weight, `sinh`, `y sinh` as the hypotheses).
* `spectralTransform_deriv` twice gives `hline (L f) t = −(t² + ¼) hline f t` for `L f = f'' − f/4`
  (`hline_L`), hence `hline φ t = (t² + ¼)² hline ψ t`.
* `PairingDensityTwoMoments.fourth_order_annihilation` gives `∫ D (t² + ¼)² Re ψ̂ = 0`.
-/

open Complex MeasureTheory Set Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppArchimedeanFrequencySplit GppArithmeticReflection GppExplicitFormulaE1 GppAutocorrTransport
  GppPairingDensity GppPairingDensityMoment GppPairingDensityTwo GppPairingDensityGreen

namespace GppPairingDensityAssembly

theorem isTestFunction_L {f : ℝ → ℝ} (hf : IsTestFunction f) :
    IsTestFunction (GppPairingDensityGreen.L f) := by
  have : GppPairingDensityGreen.L f = deriv (deriv f) + fun x => (-(1 / 4 : ℝ)) * f x := by
    funext x
    simp only [GppPairingDensityGreen.L, Pi.add_apply]
    ring
  rw [this]
  exact isTestFunction_add (isTestFunction_deriv (isTestFunction_deriv hf))
    (isTestFunction_const_mul _ hf)

/-- `(L f)^(½ + it) = −(t² + ¼) f̂(½ + it)`. -/
theorem hline_L {f : ℝ → ℝ} (hf : IsTestFunction f) (t : ℝ) :
    hline (GppPairingDensityGreen.L f) t = -(((t ^ 2 + 1 / 4 : ℝ)) : ℂ) * hline f t := by
  have hd2 := isTestFunction_deriv (isTestFunction_deriv hf)
  have e : GppPairingDensityGreen.L f = deriv (deriv f) + fun x => (-(1 / 4 : ℝ)) * f x := by
    funext x
    simp only [GppPairingDensityGreen.L, Pi.add_apply]
    ring
  unfold hline
  rw [e, spectralTransform_add' hd2 (isTestFunction_const_mul _ hf), spectralTransform_const_mul,
    spectralTransform_deriv (isTestFunction_deriv hf), spectralTransform_deriv hf]
  have h1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 / 2) = (t : ℂ) * Complex.I := by ring
  rw [h1]
  push_cast
  linear_combination ((t : ℂ) ^ 2 * spectralTransform f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
    Complex.I_sq

theorem hline_LL {ψ : ℝ → ℝ} (hψ : IsTestFunction ψ) (t : ℝ) :
    hline (GppPairingDensityGreen.L (GppPairingDensityGreen.L ψ)) t =
      (((t ^ 2 + 1 / 4) ^ 2 : ℝ) : ℂ) * hline ψ t := by
  rw [hline_L (isTestFunction_L hψ), hline_L hψ]
  push_cast
  ring

theorem integral_even_mul_odd {φ h : ℝ → ℝ} (hφ : ∀ x, φ (-x) = φ x) (hh : ∀ x, h (-x) = -h x) :
    ∫ x : ℝ, φ x * h x = 0 := by
  have := integral_neg_eq_self (fun x : ℝ => φ x * h x) volume
  simp only [hφ, hh, mul_neg] at this
  rw [MeasureTheory.integral_neg] at this
  linarith

/-- **Density with both moments killed (weak form, even test functions).** -/
theorem density_annihilator_two_moments {D : ℝ → ℝ} (hD : Measurable D) (hb : PolyBdd D)
    {L L'' : ℝ} (hL'' : 0 ≤ L'') (hLL : L'' < L)
    (H : ∀ f : ℝ → ℝ, IsTestFunction f → (∀ y : ℝ, L / 2 < |y| → f y = 0) →
      spectralTransform f 1 = 0 → spectralTransform f 0 = 0 →
        ∫ t : ℝ, D t * ‖hline f t‖ ^ 2 = 0)
    {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (hφe : ∀ x, φ (-x) = φ x)
    (hφs : ∀ x : ℝ, L'' < |x| → φ x = 0) (hc : ∫ x : ℝ, φ x * Real.cosh (x / 2) = 0)
    (hs : ∫ x : ℝ, φ x * (x * Real.sinh (x / 2)) = 0) :
    ∫ t : ℝ, D t * (hline φ t).re = 0 := by
  have cφ := hφ.1.continuous
  have int : ∀ {g : ℝ → ℝ}, Continuous g → Integrable (fun y => φ y * g y) := fun hg =>
    integrable_cs_mul cφ hg hφ.2
  have ccosh : Continuous fun y : ℝ => Real.cosh (y / 2) := by fun_prop
  have csinh : Continuous fun y : ℝ => Real.sinh (y / 2) := by fun_prop
  have cycosh : Continuous fun y : ℝ => y * Real.cosh (y / 2) := by fun_prop
  have cysinh : Continuous fun y : ℝ => y * Real.sinh (y / 2) := by fun_prop
  have z1 : ∫ y : ℝ, φ y * Real.sinh (y / 2) = 0 :=
    integral_even_mul_odd hφe fun x => by simp [Real.sinh_neg, neg_div]
  have z2 : ∫ y : ℝ, φ y * (y * Real.cosh (y / 2)) = 0 :=
    integral_even_mul_odd hφe fun x => by simp [Real.cosh_neg, neg_div]
  have hP : ∫ y : ℝ, φ y * Real.exp (y / 2) = 0 := by
    have : ∀ y : ℝ, φ y * Real.exp (y / 2) = φ y * Real.cosh (y / 2) + φ y * Real.sinh (y / 2) :=
      fun y => by rw [← mul_add, Real.cosh_add_sinh]
    simp_rw [this]
    rw [integral_add (int ccosh) (int csinh), hc, z1]; ring
  have hM : ∫ y : ℝ, φ y * Real.exp (-(y / 2)) = 0 := by
    have : ∀ y : ℝ, φ y * Real.exp (-(y / 2)) =
        φ y * Real.cosh (y / 2) - φ y * Real.sinh (y / 2) :=
      fun y => by rw [← mul_sub, Real.cosh_sub_sinh]
    simp_rw [this]
    rw [integral_sub (int ccosh) (int csinh), hc, z1]; ring
  have hP1 : ∫ y : ℝ, φ y * (y * Real.exp (y / 2)) = 0 := by
    have : ∀ y : ℝ, φ y * (y * Real.exp (y / 2)) =
        φ y * (y * Real.cosh (y / 2)) + φ y * (y * Real.sinh (y / 2)) :=
      fun y => by rw [← mul_add, ← mul_add, Real.cosh_add_sinh]
    simp_rw [this]
    rw [integral_add (int cycosh) (int cysinh), z2, hs]; ring
  have hM1 : ∫ y : ℝ, φ y * (y * Real.exp (-(y / 2))) = 0 := by
    have : ∀ y : ℝ, φ y * (y * Real.exp (-(y / 2))) =
        φ y * (y * Real.cosh (y / 2)) - φ y * (y * Real.sinh (y / 2)) :=
      fun y => by rw [← mul_sub, ← mul_sub, Real.cosh_sub_sinh]
    simp_rw [this]
    rw [integral_sub (int cycosh) (int cysinh), z2, hs]; ring
  obtain ⟨ψ, hψ, hψA, hLψ⟩ := exists_antiderivative4 hφ hL'' hφs hP hM hP1 hM1
  have hφψ : φ = GppPairingDensityGreen.L (GppPairingDensityGreen.L ψ) := funext fun x => (hLψ x).symm
  have key := fourth_order_annihilation hD hb hLL H hψ hψA
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hφψ, hline_LL hψ, Complex.re_ofReal_mul]

end GppPairingDensityAssembly

#print axioms GppPairingDensityAssembly.hline_L
#print axioms GppPairingDensityAssembly.density_annihilator_two_moments
