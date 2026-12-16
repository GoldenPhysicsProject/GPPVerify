/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ConstantWeightObstruction
import GppVerify.RiemannHypothesis.EcorrNoConstantWeight
import Mathlib.Tactic

/-!
# Certified constant-weight obstruction for `e_corr`

The constant-weight form of `e_corr` on the pole-killed window core
is false, and the obstruction is certified here in exact form:
`no_ecorrWindow` proves `¬ ∃ κ, ECorrWindow κ`, and
`no_ecorrWeight_const` restates it for the operator-weight form at a
constant weight.

The proof route is the scaling obstruction already in the tree, not
the explicit two-function ratio construction. The numeric ratios
recorded in `ConstantWeightObstruction` (`1.976` at `L = 0.2`,
`1.283` at `L = 0.4`, `0.877` at `L = 0.6`) are the regression
record that first killed the constant-weight conjecture; the
certification of the conclusion itself is
`GppEcorrNoConstant.no_constant_celestial_weight`, which excludes a
constant weight on the pole-killed class at every fixed window
length `L > 0`, by the density annihilator theorem and the
logarithmic blow-up of `ρ̄` against a rescaled profile. A constant
weight on the whole window core restricts to the fixed window
`L = log 2 / 2`, whose pole-killed test functions are window-core
members, so the scaling obstruction applies directly. No explicit
pair of core functions with proved ratio intervals is constructed
here; the conclusion those intervals were meant to certify is
proved by the stronger scaling theorem.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing
  GppWindowCancellation GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppConstantWeightObstruction

namespace GppECorrCertifiedObstruction

/-- **Certified constant-weight obstruction.** No constant celestial
weight satisfies `e_corr` on the pole-killed window core:
`¬ ∃ κ, ECorrWindow κ`. The constant-weight conjecture is false in
exact form, certified by restriction to the fixed window
`L = log 2 / 2` and the scaling obstruction
`GppEcorrNoConstant.no_constant_celestial_weight`. -/
theorem no_ecorrWindow : ¬ ∃ κ : ℝ, ECorrWindow κ := by
  rintro ⟨κ, hκ⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine GppEcorrNoConstant.no_constant_celestial_weight κ
    (L := Real.log 2 / 2) (by linarith) ?_
  intro f hf hsupp h1 h0
  have hfcore : WindowCore :=
    ⟨f, hf, ⟨h1, h0⟩, Real.log 2 / 2, by linarith, hsupp⟩
  have hid := (eCorrWindow_iff_integral_identity κ).1 hκ hfcore
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h0int : (∫ r : ℝ, (rhoBar r - κ) * ‖hline f r‖ ^ 2) = 0 :=
    (mul_eq_zero.1 hid).resolve_left hpi
  have hneg : (∫ t : ℝ, (κ - rhoBar t) * ‖hline f t‖ ^ 2) =
      -∫ t : ℝ, (rhoBar t - κ) * ‖hline f t‖ ^ 2 := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  rw [hneg, h0int, neg_zero]

/-- The operator-weight form at a constant weight is likewise
excluded: no constant function is an `e_corr` weight. The weight
the celestial side must carry is not constant; at `w = ρ̄` the
identity holds (`eCorrWeight_rhoBar`). -/
theorem no_ecorrWeight_const : ¬ ∃ κ : ℝ, ECorrWeight (fun _ => κ) := by
  rintro ⟨κ, hκ⟩
  exact no_ecorrWindow ⟨κ, (eCorrWeight_const κ).1 hκ⟩

end GppECorrCertifiedObstruction

#print axioms GppECorrCertifiedObstruction.no_ecorrWindow
#print axioms GppECorrCertifiedObstruction.no_ecorrWeight_const
