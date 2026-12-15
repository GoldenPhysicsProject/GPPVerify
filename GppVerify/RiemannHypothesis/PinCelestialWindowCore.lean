/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WindowCancellation
import GppVerify.RiemannHypothesis.ShadowTheory

/-!
# Pinning the celestial target on the pole-killed window core

The celestial target `C` in `ShadowIso shadowZeta C` is pinned here to
its concrete window-core form. The test class is the pole-killed
window core: real test functions supported in `|y| ≤ L/2` with
`L < log 2` whose two exponential moments vanish. On this core both
pairings have the common frequency form `(1/2π) ∫ w(r) ‖h_f(r)‖² dr`
(`GppPacketPairing.common_form`): the celestial packet pairing with
constant weight `κ = (2π)² ∫ |χ|²`, the arithmetic zero-sum pairing
with weight `ρ̄`, split as `archNeg f + archFar f` at the cut `t₀`
where `ρ̄` changes sign.

`ECorrWindow κ` is the `e_corr` equality on this core, stated as the
integral identity it is: equality of the two pairings for every core
test function, equivalently vanishing of
`(1/2π) ∫ (ρ̄(r) - κ) ‖h_f(r)‖² dr` for every core test function
(`eCorrWindow_iff_integral_identity`). The weights themselves differ
and no constant relates them (`rhoBar_not_const`,
`rhoBar_changes_sign`); the identity is a statement about the
integrals against the core's frequency profiles, not about the
weights. The negative part is strictly negative on every nonzero
core function and the far part nonnegative
(`windowCore_archNeg_neg`, `windowCore_archFar_nonneg`), so the
identity, where it holds, holds by cancellation between the two
archimedean parts against the constant celestial weight.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId

namespace GppPinCelestial

/-- **The pole-killed window core**: real test functions supported in
`|y| ≤ L/2` for some `L < log 2`, with both exponential moments
vanishing. This is the dense core of the arch_far form domain in the
README's description of `e_corr`, as a concrete test class. -/
def WindowCore : Type :=
  {f : ℝ → ℝ // IsTestFunction f ∧ PoleKilled f ∧
    ∃ L : ℝ, L < Real.log 2 ∧ ∀ y : ℝ, L / 2 < |y| → f y = 0}

/-- The arithmetic pairing on the core, in archimedean split form:
`archNeg f + archFar f`. -/
noncomputable def arithmeticForm (f : WindowCore) : ℝ :=
  archNeg f.1 + archFar f.1

/-- The celestial pairing on the core at constant weight `κ`, in
frequency form `(1/2π) ∫ κ ‖h_f(r)‖² dr`. For the packet pairing
`κ = (2π)² ∫ |χ|²` by `GppPacketPairing.packetPairing_frequency`. -/
noncomputable def celestialForm (κ : ℝ) (f : WindowCore) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, κ * ‖hline f.1 r‖ ^ 2

/-- **`e_corr` on the window core at celestial weight `κ`**: the
arithmetic zero-sum pairing equals the celestial pairing for every
core test function. -/
def ECorrWindow (κ : ℝ) : Prop :=
  ∀ f : WindowCore,
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (celestialForm κ f : ℂ)

/-- On the core the zero sum is the arithmetic form. -/
theorem zeroSum_windowCore (f : WindowCore) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (arithmeticForm f : ℂ) := by
  obtain ⟨hf, hk, L, hL, hsupp⟩ := f.2
  rw [zeroSum_autocorr_eq_poleKilled hf hsupp hL hk, ← archNeg_add_archFar hf]
  rfl

/-- The negative archimedean part is strictly negative on every
nonzero core function. -/
theorem windowCore_archNeg_neg (f : WindowCore) (hne : ∃ y, f.1 y ≠ 0) :
    archNeg f.1 < 0 :=
  archNeg_neg f.2.1 hne

/-- The far archimedean part is nonnegative on the core. -/
theorem windowCore_archFar_nonneg (f : WindowCore) : 0 ≤ archFar f.1 :=
  archFar_nonneg f.1

/-- **`e_corr` on the core is the integral identity**: equality of
the pairings for every core function holds exactly when
`(1/2π) ∫ (ρ̄(r) - κ) ‖h_f(r)‖² dr = 0` for every core function.
The weights differ; the identity is about the integrals. -/
theorem eCorrWindow_iff_integral_identity (κ : ℝ) :
    ECorrWindow κ ↔ ∀ f : WindowCore,
      (1 / (2 * Real.pi)) * ∫ r : ℝ, (rhoBar r - κ) * ‖hline f.1 r‖ ^ 2 = 0 := by
  constructor
  · intro h f
    have hf := h f
    rw [zeroSum_windowCore f] at hf
    have hreal : arithmeticForm f = celestialForm κ f := by
      exact_mod_cast hf
    have hsplit : arithmeticForm f =
        (1 / (2 * Real.pi)) * ∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2 := by
      unfold arithmeticForm
      rw [archNeg_add_archFar f.2.1]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
      have h := integrable_sq_rhoBar f.2.1
      refine h.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint2 : Integrable (fun r : ℝ => κ * ‖hline f.1 r‖ ^ 2) :=
      (GppArchimedeanFrequencySplit.integrable_sq f.2.1).const_mul κ
    have hsub : (∫ r : ℝ, (rhoBar r - κ) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, κ * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    rw [hsub]
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have : (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, κ * ‖hline f.1 r‖ ^ 2 := by
      apply mul_left_cancel₀ hpi
      rw [← hsplit, hreal]
      rfl
    rw [this, sub_self, mul_zero]
  · intro h f
    rw [zeroSum_windowCore f]
    have hf := h f
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have hint1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
      have h1 := integrable_sq_rhoBar f.2.1
      refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint2 : Integrable (fun r : ℝ => κ * ‖hline f.1 r‖ ^ 2) :=
      (GppArchimedeanFrequencySplit.integrable_sq f.2.1).const_mul κ
    have hsub : (∫ r : ℝ, (rhoBar r - κ) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) -
          ∫ r : ℝ, κ * ‖hline f.1 r‖ ^ 2 := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    have hint0 : (∫ r : ℝ, (rhoBar r - κ) * ‖hline f.1 r‖ ^ 2) = 0 :=
      (mul_eq_zero.1 hf).resolve_left hpi
    rw [hsub] at hint0
    have heq : (∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, κ * ‖hline f.1 r‖ ^ 2 := sub_eq_zero.1 hint0
    have hreal : arithmeticForm f = celestialForm κ f := by
      unfold arithmeticForm celestialForm
      rw [archNeg_add_archFar f.2.1]
      congr 1
      rw [← heq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    exact_mod_cast hreal

/-- Where `e_corr` holds on the core, it holds by cancellation: the
far part exceeds the celestial form by exactly `|archNeg|` on every
nonzero core function. -/
theorem eCorrWindow_archFar_eq (κ : ℝ) (h : ECorrWindow κ) (f : WindowCore) :
    archFar f.1 = celestialForm κ f - archNeg f.1 := by
  have hf := h f
  rw [zeroSum_windowCore f] at hf
  have hreal : arithmeticForm f = celestialForm κ f := by
    exact_mod_cast hf
  unfold arithmeticForm at hreal
  linarith

end GppPinCelestial

#print axioms GppPinCelestial.zeroSum_windowCore
#print axioms GppPinCelestial.windowCore_archNeg_neg
#print axioms GppPinCelestial.eCorrWindow_iff_integral_identity
#print axioms GppPinCelestial.eCorrWindow_archFar_eq
