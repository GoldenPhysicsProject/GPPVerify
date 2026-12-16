/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.PolarizationGaugeCocycle
import Mathlib.Tactic

/-!
# Rank-two projective system, abstract layer

The gauge-cocycle layer (`PolarizationGaugeCocycle`) says a gauge
transition is a nonzero rescaling and does not move the ray. This
module packages that projectively. A `RankTwoProjectiveSystem` is a
real vector space carrying a form that vanishes on the diagonal, is
homogeneous in its first argument, and is nondegenerate in its first
argument, together with a quarter-turn pairing nonzero vectors
nontrivially with their turn. The abstract hypotheses do not fix the
dimension; rank two is the target instantiation. A gauge choice is a
nonzero vector;
its projective point is its ray. Then:

* a gauge transition is the identity on projective points
  (`point_eq_of_gaugeTransition`);
* transition scalars obey the triple cocycle
  `c₁₂ * c₂₃ = c₁₃` (`triple_cocycle`);
* cheapest falsifier: whenever the quarter-turn of a nonzero choice
  is nonzero, the turn moves its projective point
  (`quarterTurn_point_ne`). Symmetry is
  not gauge freedom, at point level as at vector level.

Abstract layer only: Contact/Sky instantiations and the
`SkyContactIntertwiner` are next in the sequence.
-/

namespace GppRankTwoProjectiveSystem

/-- A rank-two projective system, abstract layer: a real vector
space with a diagonal-vanishing, first-argument-homogeneous,
first-argument-nondegenerate form and a quarter-turn pairing every
nonzero vector nontrivially with its turn. -/
structure RankTwoProjectiveSystem (V : Type*) [AddCommGroup V]
    [Module ℝ V] where
  /-- The form. -/
  form : V → V → ℝ
  /-- Alternating property. -/
  form_self : ∀ x : V, form x x = 0
  /-- Linearity in the first argument, scalar form. -/
  form_smul_left : ∀ (c : ℝ) (x y : V), form (c • x) y = c * form x y
  /-- Nondegeneracy. -/
  form_nondegenerate : ∀ x : V, (∀ y : V, form x y = 0) → x = 0
  /-- The quarter-turn symmetry. -/
  quarterTurn : V → V
  /-- The quarter-turn pairs every nonzero vector nontrivially with
  its turn: the falsifier hypothesis. -/
  form_quarterTurn_ne_zero : ∀ x : V, x ≠ 0 →
    form x (quarterTurn x) ≠ 0

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (S : RankTwoProjectiveSystem V)

/-- A gauge choice: a nonzero vector. -/
abbrev GaugeChoice := {e : V // e ≠ 0}

/-- The ray through `e`: its nonzero rescalings. -/
def Ray (e : V) : Set V :=
  {x | ∃ c : ℝ, c ≠ 0 ∧ x = c • e}

/-- The projective point of a gauge choice: its ray. -/
def point (e : GaugeChoice (V := V)) : Set V := Ray e.1

/-- Gauge transition with named scalar: `e' = c • e`, `c ≠ 0`. -/
def GaugeTransition (c : ℝ) (e e' : V) : Prop :=
  c ≠ 0 ∧ e' = c • e

/-- **Gauge transition is the identity on projective points.**
Rescaling a gauge choice does not move its point. -/
theorem point_eq_of_gaugeTransition {c : ℝ} {e e' : GaugeChoice (V := V)}
    (h : GaugeTransition c e.1 e'.1) : point e' = point e := by
  obtain ⟨hc, he'⟩ := h
  unfold point Ray
  rw [he']
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, mul_ne_zero hd hc, by rw [smul_smul]⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d / c, div_ne_zero hd hc, ?_⟩
    rw [smul_smul, div_mul_cancel₀ d hc]

/-- The transition scalar is unique for a nonzero choice. -/
theorem transition_scalar_unique {e : V} (he : e ≠ 0)
    {c d : ℝ} (hc : c • e = d • e) : c = d := by
  by_contra hne
  have hzero : (c - d) • e = 0 := by
    rw [sub_smul, hc, sub_self]
  rcases smul_eq_zero.1 hzero with h | h
  · exact hne (sub_eq_zero.1 h)
  · exact he h

/-- **Triple cocycle.** Transitions `e₁ → e₂` at scalar `c₁₂`,
`e₂ → e₃` at scalar `c₂₃`, and `e₁ → e₃` at scalar `c₁₃` satisfy
`c₁₂ * c₂₃ = c₁₃`. -/
theorem triple_cocycle {e₁ e₂ e₃ : V} (he₁ : e₁ ≠ 0)
    {c₁₂ c₂₃ c₁₃ : ℝ}
    (h₁₂ : GaugeTransition c₁₂ e₁ e₂)
    (h₂₃ : GaugeTransition c₂₃ e₂ e₃)
    (h₁₃ : GaugeTransition c₁₃ e₁ e₃) :
    c₁₂ * c₂₃ = c₁₃ := by
  obtain ⟨-, rfl⟩ := h₁₂
  obtain ⟨-, rfl⟩ := h₂₃
  obtain ⟨-, h₁₃⟩ := h₁₃
  apply transition_scalar_unique he₁
  rw [smul_smul] at h₁₃
  rw [mul_comm] at h₁₃
  exact h₁₃

/-- **Falsifier: the quarter-turn moves the projective point.**
For every gauge choice whose quarter-turn is nonzero, the point of
its quarter-turn differs from its own point; symmetry is not gauge
freedom. -/
theorem quarterTurn_point_ne (e : GaugeChoice (V := V))
    (hqt : S.quarterTurn e.1 ≠ 0) :
    point ⟨S.quarterTurn e.1, hqt⟩ ≠ point e := by
  intro hpoint
  have hmem : e.1 ∈ point ⟨S.quarterTurn e.1, hqt⟩ := by
    rw [hpoint]
    exact ⟨1, one_ne_zero, (one_smul ℝ e.1).symm⟩
  obtain ⟨c, hc, he⟩ := hmem
  have hform : S.form e.1 (S.quarterTurn e.1) = 0 := by
    have h1 : S.form (c • S.quarterTurn e.1) (S.quarterTurn e.1) =
        c * S.form (S.quarterTurn e.1) (S.quarterTurn e.1) :=
      S.form_smul_left c _ _
    rw [← he] at h1
    rw [S.form_self] at h1
    simpa using h1
  exact S.form_quarterTurn_ne_zero e.1 e.2 hform

end GppRankTwoProjectiveSystem

#print axioms GppRankTwoProjectiveSystem.point_eq_of_gaugeTransition
#print axioms GppRankTwoProjectiveSystem.triple_cocycle
#print axioms GppRankTwoProjectiveSystem.quarterTurn_point_ne
