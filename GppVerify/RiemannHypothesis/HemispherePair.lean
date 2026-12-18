/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.DiskHaarInversion
import Mathlib.Tactic

/-!
# Hemisphere pair: four hemispheres, two spheres

Daniel, 2026-12-18: pulling the discs out by `0` and `-0` (the
anti-origin) in opposite directions gives hemispheres joined at
the critical-line equator. The count is exact: **4 hemispheres,
2 spheres** — front face interior plus exterior is one Riemann
sphere, back face interior plus exterior is the second,
identical content exactly opposite in orientation and parity.
Economy is no independent content, not reducing the pair to
one. This module is the finite pair structure: two copies,
parity swap involution, equator as fixed locus, orientation
sign flipping under swap.
-/

noncomputable section

namespace GppHemispherePair

/-- A hemisphere pair: front and back copies of the same
content. The pair is the object; neither copy is independent. -/
structure HemispherePair (α : Type*) where
  front : α
  back : α

/-- Parity swap: front and back exchange. -/
def paritySwap {α : Type*} (x : HemispherePair α) :
    HemispherePair α where
  front := x.back
  back := x.front

/-- Parity swap is an involution. -/
theorem paritySwap_paritySwap {α : Type*}
    (x : HemispherePair α) :
    paritySwap (paritySwap x) = x := by
  cases x
  rfl

/-- The equator: fixed locus of parity swap, where front and
back agree. Zeros live on the equator. -/
def OnEquator {α : Type*} (x : HemispherePair α) : Prop :=
  x.front = x.back

theorem paritySwap_eq_self_iff {α : Type*}
    (x : HemispherePair α) :
    paritySwap x = x ↔ OnEquator x := by
  constructor
  · intro h
    have h1 := congrArg HemispherePair.front h
    exact h1.symm
  · intro h
    cases x
    simp only [paritySwap, OnEquator, HemispherePair.mk.injEq] at h ⊢
    exact ⟨h.symm, h⟩

/-- Orientation sign: front `+1`, back `-1`. Swap flips it.
Neither half is negative; sign lives in the reading. -/
def orientationSign (front : Bool) : ℤ :=
  if front then 1 else -1

theorem orientationSign_swap (front : Bool) :
    orientationSign (!front) = -orientationSign front := by
  cases front <;> simp [orientationSign]

/-- Identical content, opposite parity: the diagonal pair
carries one datum twice, and swap fixes it exactly. -/
def diagonal {α : Type*} (a : α) : HemispherePair α where
  front := a
  back := a

theorem diagonal_onEquator {α : Type*} (a : α) :
    OnEquator (diagonal a) := rfl

theorem paritySwap_diagonal {α : Type*} (a : α) :
    paritySwap (diagonal a) = diagonal a := rfl

/-- The four hemispheres: front interior, front exterior, back
interior, back exterior. Two spheres, each interior plus
exterior; parity exchanges the spheres. -/
structure FourHemispheres (α : Type*) where
  frontInterior : α
  frontExterior : α
  backInterior : α
  backExterior : α

/-- Parity on four hemispheres exchanges front and back,
interior with interior and exterior with exterior: identical
content, opposite orientation. -/
def fourParity {α : Type*} (x : FourHemispheres α) :
    FourHemispheres α where
  frontInterior := x.backInterior
  frontExterior := x.backExterior
  backInterior := x.frontInterior
  backExterior := x.frontExterior

theorem fourParity_fourParity {α : Type*}
    (x : FourHemispheres α) :
    fourParity (fourParity x) = x := by
  cases x
  rfl

/-- Inversion within a sphere exchanges interior and exterior:
the exterior is the interior viewed from the anti-origin. -/
def sphereInversion {α : Type*} (x : FourHemispheres α) :
    FourHemispheres α where
  frontInterior := x.frontExterior
  frontExterior := x.frontInterior
  backInterior := x.backExterior
  backExterior := x.backInterior

theorem sphereInversion_sphereInversion {α : Type*}
    (x : FourHemispheres α) :
    sphereInversion (sphereInversion x) = x := by
  cases x
  rfl

/-- Parity and inversion commute: the Klein four of the fold. -/
theorem fourParity_sphereInversion_comm {α : Type*}
    (x : FourHemispheres α) :
    fourParity (sphereInversion x) =
      sphereInversion (fourParity x) := by
  cases x
  rfl

end GppHemispherePair

end

#print axioms GppHemispherePair.paritySwap_eq_self_iff
#print axioms GppHemispherePair.fourParity_sphereInversion_comm
