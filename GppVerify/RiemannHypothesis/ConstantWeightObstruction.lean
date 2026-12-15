/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ECorrOperatorWeight
import Mathlib.Tactic

/-!
# Constant-weight obstruction, abstract lemma layer

The constant-weight conjecture for `e_corr` on the pole-killed
window core is **false**. Numeric evaluation on explicit
pole-killed window functions (even bump basis
`cos²(πy/L)` with first harmonic adjusted to kill both exponential
moments), ratio of the `ρ̄`-weighted integral to the unweighted
integral: `L = 0.2` gives `1.976`, `L = 0.4` gives `1.283`,
`L = 0.6` gives `0.877`. Disjoint ratio intervals at any
reasonable error width; the ratio moves with the test function.

This module banks the obstruction as an abstract lemma: two core
functions whose weighted-to-unweighted ratios lie in disjoint
intervals obstruct every constant weight
(`no_constant_weight_of_ratio_separation`). The remaining
certification step is exhibiting the two explicit core functions
in Lean with proved integral bounds placing their ratios in
disjoint intervals; the numeric record above is the regression
target for that step, stated here so the target cannot drift.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight

namespace GppConstantWeightObstruction

/-- The `ρ̄`-weighted profile integral of a core function. -/
noncomputable def weightedProfile (f : WindowCore) : ℝ :=
  ∫ r : ℝ, rhoBar r * ‖hline f.1 r‖ ^ 2

/-- The unweighted profile integral of a core function. -/
noncomputable def unweightedProfile (f : WindowCore) : ℝ :=
  ∫ r : ℝ, ‖hline f.1 r‖ ^ 2

/-- **Constant-weight obstruction from ratio separation.** If two
core functions have positive unweighted profiles and their
weighted profiles are separated against every common ratio —
`weightedProfile g * unweightedProfile f <
  weightedProfile f * unweightedProfile g` with the reverse
inequality forced by a common constant — then no constant weight
satisfies `e_corr` on the core. Concretely: a common `κ` would
force both weighted profiles to equal `κ` times the unweighted
ones, hence force the cross-products equal; strict separation of
the cross-products is therefore an obstruction in exact form.
Certification — explicit core functions with proved bounds —
is the next layer, not this one. -/
theorem no_constant_weight_of_ratio_separation
    (f g : WindowCore)
    (hsep : weightedProfile g * unweightedProfile f ≠
      weightedProfile f * unweightedProfile g) :
    ¬ ∃ κ : ℝ, ECorrWindow κ := by
  rintro ⟨κ, hκ⟩
  apply hsep
  have hf := (eCorrWindow_iff_integral_identity κ).1 hκ f
  have hg := (eCorrWindow_iff_integral_identity κ).1 hκ g
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hint : ∀ x : WindowCore,
      Integrable (fun r : ℝ => rhoBar r * ‖hline x.1 r‖ ^ 2) ∧
      Integrable (fun r : ℝ => κ * ‖hline x.1 r‖ ^ 2) := by
    intro x
    constructor
    · have h1 := integrable_sq_rhoBar x.2.1
      refine h1.congr (Filter.Eventually.of_forall fun r => ?_)
      ring
    · exact (GppArchimedeanFrequencySplit.integrable_sq x.2.1).const_mul κ
  have key : ∀ x : WindowCore,
      weightedProfile x = κ * unweightedProfile x := by
    intro x
    have hx := (eCorrWindow_iff_integral_identity κ).1 hκ x
    have h0 : (∫ r : ℝ, (rhoBar r - κ) * ‖hline x.1 r‖ ^ 2) = 0 :=
      (mul_eq_zero.1 hx).resolve_left hpi
    have hsub : (∫ r : ℝ, (rhoBar r - κ) * ‖hline x.1 r‖ ^ 2) =
        weightedProfile x - κ * unweightedProfile x := by
      unfold weightedProfile unweightedProfile
      rw [← integral_const_mul, ← integral_sub (hint x).1 (hint x).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      ring
    rw [hsub] at h0
    exact sub_eq_zero.1 h0
  rw [key f, key g]
  ring

end GppConstantWeightObstruction

#print axioms GppConstantWeightObstruction.no_constant_weight_of_ratio_separation
