/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PinCelestialWindowCore
import GppVerify.RiemannHypothesis.PairingDensityTwoMoments

/-!
# The dilation-vacuum Plancherel identity on the window core

`Ψ_corr f r = h_f(r)` is the dilation-character coefficient of a core
test function at principal-series parameter `1/2 + ir`. Dilation in
the log variable is translation `f ↦ f(· - a)`; on the principal
series it acts by the phase `e^{ira}` (`psiCorr_dilate`), so
`|Ψ_corr|` is dilation invariant (`norm_psiCorr_dilate`).

The Plancherel identity: the celestial form at constant weight `κ`
is `κ` times the vacuum norm `autocorr f 0 = ∫ f²`
(`celestialForm_eq_vacuumNorm`), from `integral_sq`, the frequency
form of the packet Plancherel identity `pssPacketPlancherel_one`
through `packetPairing_frequency`.

With the arithmetic form in the same `Ψ_corr` density, `e_corr` on
the core is the statement that the `ρ̄`-weighted `|Ψ_corr|²` integral
equals `κ` times the vacuum norm for every core function
(`eCorrWindow_iff_vacuumNorm`).
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial

namespace GppPinCelestialPlancherel

/-- The dilation-character coefficient at principal-series parameter
`1/2 + ir`: `Ψ_corr f r = h_f(r)`. -/
noncomputable def psiCorr (f : ℝ → ℝ) (r : ℝ) : ℂ := hline f r

/-- Dilation in the log variable, `f ↦ f(· - a)`. -/
def dilate (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun u => f (u - a)

/-- **Dilation acts on `Ψ_corr` by the principal-series phase**
`e^{ira}`. -/
theorem psiCorr_dilate (f : ℝ → ℝ) (a r : ℝ) :
    psiCorr (dilate a f) r = Complex.exp ((r * a : ℝ) * Complex.I) * psiCorr f r := by
  unfold psiCorr dilate hline
  rw [GppPairingDensityTwo.spectralTransform_translate]
  congr 2
  push_cast
  ring

/-- The modulus of `Ψ_corr` is dilation invariant. -/
theorem norm_psiCorr_dilate (f : ℝ → ℝ) (a r : ℝ) :
    ‖psiCorr (dilate a f) r‖ = ‖psiCorr f r‖ := by
  rw [psiCorr_dilate, norm_mul, Complex.norm_exp]
  simp

/-- **Plancherel**: the celestial form at constant weight `κ` is `κ`
times the vacuum norm `autocorr f 0 = ∫ f²`. -/
theorem celestialForm_eq_vacuumNorm (κ : ℝ) (f : WindowCore) :
    celestialForm κ f = κ * autocorr f.1 0 := by
  unfold celestialForm
  rw [integral_const_mul, GppArchimedeanFrequencySplit.integral_sq f.2.1]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp

/-- The arithmetic form in `Ψ_corr` density:
`(1/2π) ∫ ρ̄(r) |Ψ_corr f r|² dr`. -/
noncomputable def arithmeticWeightForm (f : WindowCore) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, rhoBar r * ‖psiCorr f.1 r‖ ^ 2

theorem arithmeticWeightForm_eq (f : WindowCore) :
    arithmeticWeightForm f = arithmeticForm f := by
  unfold arithmeticWeightForm arithmeticForm psiCorr
  rw [archNeg_add_archFar f.2.1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  ring

/-- **`e_corr` on the core against the vacuum norm**: the
`ρ̄`-weighted `|Ψ_corr|²` integral equals `κ` times the vacuum norm
for every core function, exactly when `ECorrWindow κ` holds. -/
theorem eCorrWindow_iff_vacuumNorm (κ : ℝ) :
    ECorrWindow κ ↔ ∀ f : WindowCore,
      arithmeticWeightForm f = κ * autocorr f.1 0 := by
  constructor
  · intro h f
    have hf := h f
    rw [zeroSum_windowCore f] at hf
    have hreal : arithmeticForm f = celestialForm κ f := by
      exact_mod_cast hf
    rw [arithmeticWeightForm_eq, hreal, celestialForm_eq_vacuumNorm]
  · intro h f
    rw [zeroSum_windowCore f]
    have hreal : arithmeticForm f = celestialForm κ f := by
      rw [← arithmeticWeightForm_eq, h f, celestialForm_eq_vacuumNorm]
    exact_mod_cast hreal

end GppPinCelestialPlancherel

#print axioms GppPinCelestialPlancherel.psiCorr_dilate
#print axioms GppPinCelestialPlancherel.norm_psiCorr_dilate
#print axioms GppPinCelestialPlancherel.celestialForm_eq_vacuumNorm
#print axioms GppPinCelestialPlancherel.eCorrWindow_iff_vacuumNorm
