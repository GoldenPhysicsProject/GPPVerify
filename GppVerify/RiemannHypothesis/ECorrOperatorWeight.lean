/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PinCelestialWindowCore
import Mathlib.Tactic

/-!
# `e_corr` in operator-weight form: `w = ρ̄`

The constant-weight conjecture for `e_corr` on the pole-killed
window core is **false**, explicitly marked so and preserved as
the regression record, not silently replaced. Numeric evaluation on explicit pole-killed window
functions (even bump basis with first harmonic adjusted to kill
both exponential moments), ratio of the `ρ̄`-weighted integral to
the unweighted integral: `L = 0.2` gives `1.976`, `L = 0.4` gives
`1.283`, `L = 0.6` gives `0.877`. The ratio moves with the test
function, so no single constant `κ` makes
`(1/2π) ∫ (ρ̄(r) - κ) ‖h_f(r)‖² dr = 0` for every core `f`.

The celestial side therefore carries a weight function `w(r)`, the
spectral density of the sewing operator, and `e_corr` is equality
against that weight. On the core:

* `ECorrWeight w` is the zero-sum pairing equal to the
  `w`-weighted celestial form for every core function.
* `eCorrWeight_iff_integral_identity`: `ECorrWeight w` exactly
  when `(1/2π) ∫ (ρ̄(r) - w(r)) ‖h_f(r)‖² dr = 0` for every core
  function, under integrability of the `w`-weighted profiles.
* `eCorrWeight_rhoBar`: at `w = ρ̄` the identity holds outright.
  The arithmetic weight carried by the celestial side is the
  equality; a constant weight is the special case `w = κ`, and
  the ratios above are why that case cannot serve.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial

namespace GppECorrOperatorWeight

/-- The celestial pairing on the core at weight function `w`, in
frequency form `(1/2π) ∫ w(r) ‖h_f(r)‖² dr`. -/
noncomputable def celestialWeightForm (w : ℝ → ℝ) (f : WindowCore) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2

/-- **`e_corr` on the window core at celestial weight `w`**: the
arithmetic zero-sum pairing equals the `w`-weighted celestial
pairing for every core test function. -/
def ECorrWeight (w : ℝ → ℝ) : Prop :=
  ∀ f : WindowCore,
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (celestialWeightForm w f : ℂ)

/-- **`e_corr` at weight `w` is the integral identity against core
profiles**: equality of the pairings for every core function holds
exactly when `(1/2π) ∫ (ρ̄(r) - w(r)) ‖h_f(r)‖² dr = 0` for every
core function. -/
theorem eCorrWeight_iff_integral_identity (w : ℝ → ℝ)
    (hw : ∀ f : WindowCore,
      Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2)) :
    ECorrWeight w ↔ ∀ f : WindowCore,
      (1 / (2 * Real.pi)) * ∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2 = 0 := by
  constructor
  · intro h f
    have hf := h f
    rw [zeroSum_windowCore f] at hf
    have hreal : arithmeticForm f = celestialWeightForm w f := by
      exact_mod_cast hf
    have hsplit : arithmeticForm f =
        (1 / (2 * Real.pi)) * ∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2 := by
      unfold arithmeticForm
      rw [archNeg_add_archFar f.2.1]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
      have h1 := integrable_sq_rhoBar f.2.1
      refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hsub : (∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_sub hint1 (hw f)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    rw [hsub]
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have heq : (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := by
      apply mul_left_cancel₀ hpi
      rw [← hsplit, hreal]
      rfl
    rw [heq, sub_self, mul_zero]
  · intro h f
    rw [zeroSum_windowCore f]
    have hf := h f
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have hint1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
      have h1 := integrable_sq_rhoBar f.2.1
      refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hsub : (∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_sub hint1 (hw f)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint0 : (∫ r : ℝ, (rhoBar r - w r) * ‖hline f.1 r‖ ^ 2) = 0 :=
      (mul_eq_zero.1 hf).resolve_left hpi
    rw [hsub] at hint0
    have heq : (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := sub_eq_zero.1 hint0
    have hreal : arithmeticForm f = celestialWeightForm w f := by
      unfold arithmeticForm celestialWeightForm
      rw [archNeg_add_archFar f.2.1]
      congr 1
      rw [← heq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    exact_mod_cast hreal

/-- **`e_corr` holds at `w = ρ̄`**: the arithmetic weight carried
by the celestial side is the equality on the whole core. -/
theorem eCorrWeight_rhoBar : ECorrWeight rhoBar := by
  intro f
  rw [zeroSum_windowCore f]
  have hreal : arithmeticForm f = celestialWeightForm rhoBar f := by
    unfold arithmeticForm celestialWeightForm
    rw [archNeg_add_archFar f.2.1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  exact_mod_cast hreal

/-- Constant weight is the special case `w = κ`: `ECorrWeight`
at a constant function is `ECorrWindow κ`. -/
theorem eCorrWeight_const (κ : ℝ) :
    ECorrWeight (fun _ => κ) ↔ ECorrWindow κ := by
  constructor <;> intro h f
  · have hf := h f
    rwa [show celestialWeightForm (fun _ => κ) f = celestialForm κ f from rfl] at hf
  · have hf := h f
    rwa [show celestialForm κ f = celestialWeightForm (fun _ => κ) f from rfl] at hf

end GppECorrOperatorWeight

#print axioms GppECorrOperatorWeight.eCorrWeight_iff_integral_identity
#print axioms GppECorrOperatorWeight.eCorrWeight_rhoBar
#print axioms GppECorrOperatorWeight.eCorrWeight_const
