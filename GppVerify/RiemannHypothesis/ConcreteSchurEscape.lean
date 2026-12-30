/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PoleMomentCoordinates
import GppVerify.RiemannHypothesis.SchurEscape
import GppVerify.RiemannHypothesis.WeilFormHilbert
import Mathlib.Tactic

/-!
# Concrete escape: translated packets bound the Schur form

Daniel's order (2026-12-29): figure out `e_corr`. This instantiates the
escape hypotheses at the concrete Weil form:

* `moment1_shift`, `moment0_shift`: translating a packet by `t` scales
  its pole moments by `e^{t/2}` and `e^{-t/2}`.
* `weilValue_shift`: the Weil value `weilForm (autocorr f)` is unchanged
  by translation, from `weilBilFun_shift` and `weilBilFun_self`.
* `hyperbola_bound_of_inf_le`: if the Schur form at any coordinates is
  at most the Weil value of every test representative with those
  coordinates (the infimum property, named hypothesis), then along the
  hyperbola it is bounded by the fixed packet's value.
* `matrix_zero_concrete`: with the sign condition, the Schur matrix is
  zero, using the bump packet whose moments are positive.

The infimum property and the sign condition are named hypotheses, not
asserted. What is proved is that every concrete input to the escape —
moment scaling, value invariance, a packet with both moments nonzero —
holds in the tree.
-/

noncomputable section

namespace GppConcreteEscape

open MeasureTheory GppPoleMoments GppSchurEscape GppArithmeticReflection
  GppWeilHilbert GppZeroHilbert GppMeyerSpectralWeil

theorem moment1_shift (t : ℝ) (f : ℝ → ℝ) :
    moment1 (shift t f) = Real.exp (t / 2) * moment1 f := by
  unfold moment1 shift
  have h1 : (∫ u : ℝ, f (u - t) * Real.exp (u / 2))
      = ∫ v : ℝ, f v * Real.exp ((v + t) / 2) := by
    have h := integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun v : ℝ => f v * Real.exp ((v + t) / 2)) t
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring_nf
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show (v + t) / 2 = t / 2 + v / 2 by ring, Real.exp_add]
  ring

theorem moment0_shift (t : ℝ) (f : ℝ → ℝ) :
    moment0 (shift t f) = Real.exp (-t / 2) * moment0 f := by
  unfold moment0 shift
  have h1 : (∫ u : ℝ, f (u - t) * Real.exp (-u / 2))
      = ∫ v : ℝ, f v * Real.exp (-(v + t) / 2) := by
    have h := integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun v : ℝ => f v * Real.exp (-(v + t) / 2)) t
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring_nf
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show -(v + t) / 2 = -t / 2 + -v / 2 by ring, Real.exp_add]
  ring

/-- The Weil value is translation invariant. -/
theorem weilValue_shift (t : ℝ) (f : ℝ → ℝ) :
    weilForm (autocorr (shift t f)) = weilForm (autocorr f) := by
  rw [← weilBilFun_self (shift t f), ← weilBilFun_self f]
  exact weilBilFun_shift t f f

/-- **Hyperbola bound from the infimum property**: translated packets
are representatives of the hyperbola cosets with fixed Weil value. -/
theorem hyperbola_bound_of_inf_le {s11 s12 s22 : ℝ} {f : ℝ → ℝ}
    (hf : IsTestFunction f)
    (hinf : ∀ x y : ℝ, ∀ g : ℝ → ℝ, IsTestFunction g →
      moment1 g = x → moment0 g = y →
      schurForm s11 s12 s22 x y ≤ weilForm (autocorr g))
    (t : ℝ) :
    schurForm s11 s12 s22 (Real.exp (t / 2) * moment1 f)
      (Real.exp (-t / 2) * moment0 f) ≤ weilForm (autocorr f) := by
  have h := hinf _ _ (shift t f) (isTestFunction_shift t hf)
    (moment1_shift t f) (moment0_shift t f)
  rwa [weilValue_shift] at h

/-- **Concrete matrix zero**: sign plus the infimum property, at the
bump packet with positive moments. -/
theorem matrix_zero_concrete {s11 s12 s22 : ℝ}
    (hpsd : ∀ x y : ℝ, 0 ≤ schurForm s11 s12 s22 x y)
    (hinf : ∀ x y : ℝ, ∀ g : ℝ → ℝ, IsTestFunction g →
      moment1 g = x → moment0 g = y →
      schurForm s11 s12 s22 x y ≤ weilForm (autocorr g)) :
    s11 = 0 ∧ s22 = 0 ∧ s12 = 0 := by
  exact matrix_zero_of_psd_hyperbola
    (ne_of_gt moment1_bump_pos) (ne_of_gt moment0_bump_pos) hpsd
    (fun t => hyperbola_bound_of_inf_le bump_isTestFunction hinf t)

end GppConcreteEscape

end

#print axioms GppConcreteEscape.moment1_shift
#print axioms GppConcreteEscape.weilValue_shift
#print axioms GppConcreteEscape.matrix_zero_concrete
