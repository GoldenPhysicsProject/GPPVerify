/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.PolarizationSelectorNoGo
import Mathlib.Tactic

/-!
# Polarization gauge cocycle, finite layer

`e` is gauge data (`GppPolarizationSelectorNoGo`): no canonical
polarization selector exists. What the gauge choices carry is a
cocycle. Two choices are gauge-equivalent when one is a nonzero
rescaling of the other (`GaugeTransition`); the transition scalar
is unique for nonzero `e` (`transition_scalar_unique`), transitions
compose by multiplying scalars (the cocycle identity,
`gaugeTransition_trans_scalar`), and the ray through `e` is
unchanged by the transition (`ray_eq_of_gaugeTransition`): the
`e`-transition is the identity on ray coordinates, with coordinate
rescaling `a ↦ a / c` (`coord_transition`).

Cheapest falsifier: the quarter-turn of a nonzero `e` is not a
gauge transition of `e` (`quarterTurn_not_gaugeTransition`), since
`skyForm e (quarterTurn e) = e₀² + e₁² > 0` while gauge-equivalent
choices pair to zero by the alternating property. Gauge freedom is
rescaling only; symmetry moves the ray.

Next in the sequence: `RankTwoProjectiveSystem`, Contact/Sky
instantiations, `SkyContactIntertwiner` unique up to sign, LeBrun
external named.
-/

namespace GppPolarizationGaugeCocycle

open GppPolarizationSelectorNoGo

/-- Gauge transition between polarization choices: `e'` is a
nonzero rescaling of `e`, with transition scalar `c`. -/
def GaugeTransition (e e' : SkyPlane) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ e' = c • e

/-- The ray through `e`: nonzero rescalings of `e`. -/
def Ray (e : SkyPlane) : Set SkyPlane :=
  {x | ∃ c : ℝ, c ≠ 0 ∧ x = c • e}

/-- Identity transition: every choice is gauge-equivalent to
itself with scalar `1`. -/
theorem gaugeTransition_refl (e : SkyPlane) : GaugeTransition e e :=
  ⟨1, one_ne_zero, (one_smul ℝ e).symm⟩

/-- Transitions invert: scalar `c` inverts to `c⁻¹`. -/
theorem gaugeTransition_symm {e e' : SkyPlane}
    (h : GaugeTransition e e') : GaugeTransition e' e := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Cocycle composition.** Transitions compose: scalars
multiply. -/
theorem gaugeTransition_trans {e e' e'' : SkyPlane}
    (h₁ : GaugeTransition e e') (h₂ : GaugeTransition e' e'') :
    GaugeTransition e e'' := by
  obtain ⟨c, hc, rfl⟩ := h₁
  obtain ⟨d, hd, rfl⟩ := h₂
  exact ⟨d * c, mul_ne_zero hd hc, by rw [smul_smul]⟩

/-- **Cocycle identity in scalar form.** The composite transition
scalar is the product of the two transition scalars. -/
theorem gaugeTransition_trans_scalar {e : SkyPlane} {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) :
    GaugeTransition e ((d * c) • e) :=
  ⟨d * c, mul_ne_zero hd hc, rfl⟩

/-- The transition scalar is unique for nonzero `e`: gauge data
determines its cocycle. -/
theorem transition_scalar_unique {e : SkyPlane} (he : e ≠ 0)
    {c d : ℝ} (hc : c • e = d • e) : c = d := by
  by_contra hne
  have : (c - d) • e = 0 := by
    rw [sub_smul, hc, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact hne (sub_eq_zero.1 h)
  · exact he h

/-- **Identity on rays.** A gauge transition does not move the
ray: `Ray e' = Ray e`. -/
theorem ray_eq_of_gaugeTransition {e e' : SkyPlane}
    (h : GaugeTransition e e') : Ray e' = Ray e := by
  obtain ⟨c, hc, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, mul_ne_zero hd hc, by rw [smul_smul]⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d / c, div_ne_zero hd hc, ?_⟩
    rw [smul_smul, div_mul_cancel₀ d hc]

/-- **Coordinate transition.** A point at ray coordinate `a`
against `e` sits at coordinate `a / c` against `e' = c • e`: the
transition is the identity on the ray, rescaling only the
coordinate. -/
theorem coord_transition {e : SkyPlane} {c a : ℝ} (hc : c ≠ 0) :
    a • e = (a / c) • (c • e) := by
  rw [smul_smul, div_mul_cancel₀ a hc]

/-- **Falsifier.** The quarter-turn of a nonzero choice is not a
gauge transition of it: symmetry moves the ray, gauge freedom is
rescaling only. -/
theorem quarterTurn_not_gaugeTransition {e : SkyPlane} (he : e ≠ 0) :
    ¬ GaugeTransition e (quarterTurn e) := by
  rintro ⟨c, -, hc⟩
  have hform : skyForm e (quarterTurn e) = 0 := by
    rw [hc]
    simp [skyForm, ray_scaling]
    ring
  have hpos : skyForm e (quarterTurn e) = e 0 ^ 2 + e 1 ^ 2 := by
    simp [skyForm, quarterTurn]
    ring
  rw [hpos] at hform
  have h0 : e 0 = 0 := by
    have h := add_eq_zero_iff_of_nonneg (sq_nonneg (e 0)) (sq_nonneg (e 1))
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.1 (h.1 hform).1
  have h1 : e 1 = 0 := by
    have h := add_eq_zero_iff_of_nonneg (sq_nonneg (e 0)) (sq_nonneg (e 1))
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.1 (h.1 hform).2
  exact he (funext fun i => by fin_cases i <;> simp_all)

end GppPolarizationGaugeCocycle

#print axioms GppPolarizationGaugeCocycle.gaugeTransition_trans
#print axioms GppPolarizationGaugeCocycle.transition_scalar_unique
#print axioms GppPolarizationGaugeCocycle.ray_eq_of_gaugeTransition
#print axioms GppPolarizationGaugeCocycle.quarterTurn_not_gaugeTransition
