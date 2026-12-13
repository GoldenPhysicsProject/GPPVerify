/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.FreeFieldObject
import Mathlib.Tactic

/-!
# The two-point function from the vacuum: branch span 2

Branch span 1 linked the trunk spans by theorem and named the open
derivation: the two-point function was not yet derived from the Fock
vacuum expectation. This module derives it.

The field of mode `i` is `field i = create i + annihilate i` on the
span-3 Fock space. The vacuum expectation of two fields is the Kronecker
kernel:

`⟨vacuum, field i (field j vacuum)⟩ = if i = j then 1 else 0`,

computed from the concrete operators: annihilation kills the vacuum,
creation makes the one-particle state, and only the matching annihilation
returns it to the vacuum. Weighted by the Wick kernel, the Euclidean
two-point function of span 4 is this vacuum expectation dressed by
`exp (-(t i + t j))` — the connection as a derivation, exact hypotheses.
-/

namespace GppVacuumTwoPoint

open Complex Finset

variable {n : ℕ}

/-- The field operator of mode `i`: creation plus annihilation. -/
noncomputable def field (i : Fin n) (f : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  fun s => GppCARFock.create i f s + GppCARFock.annihilate i f s

/-- Fock inner product, linear in the second argument. -/
noncomputable def ip (f g : Finset (Fin n) → ℂ) : ℂ :=
  ∑ s : Finset (Fin n), (starRingEnd ℂ) (f s) * g s

/-- The vacuum inner product picks out the empty-configuration amplitude. -/
theorem ip_vacuum (g : Finset (Fin n) → ℂ) :
    ip GppCARFock.vacuum g = g ∅ := by
  unfold ip GppCARFock.vacuum
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- Annihilating a created vacuum returns it exactly for the matching
mode: the empty amplitude of `annihilate i (create j vacuum)`. -/
theorem annihilate_create_vacuum_empty (i j : Fin n) :
    GppCARFock.annihilate i (GppCARFock.create j GppCARFock.vacuum) ∅ =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [GppCARFock.annihilate, GppCARFock.create, GppCARFock.vacuum,
      GppCARFock.sign]
  · simp [GppCARFock.annihilate, GppCARFock.create, GppCARFock.vacuum,
      GppCARFock.sign, hij, Ne.symm hij]

/-- **The two-point function from the vacuum.**
`⟨vacuum, field i (field j vacuum)⟩` is the Kronecker kernel, derived
from the concrete span-3 operators. -/
theorem vacuum_two_point (i j : Fin n) :
    ip GppCARFock.vacuum (field i (field j GppCARFock.vacuum)) =
      if i = j then 1 else 0 := by
  rw [ip_vacuum]
  have hcreate : GppCARFock.create i (field j GppCARFock.vacuum) ∅ = 0 := by
    simp [GppCARFock.create]
  have hann : GppCARFock.annihilate i (field j GppCARFock.vacuum) ∅ =
      if i = j then 1 else 0 := by
    have hfield : field j GppCARFock.vacuum =
        GppCARFock.create j GppCARFock.vacuum := by
      funext s
      simp [field, GppCARFock.annihilate_vacuum]
    rw [hfield]
    exact annihilate_create_vacuum_empty i j
  simp [field, hcreate, hann]

/-- The Euclidean two-point kernel of span 4 as the vacuum expectation
dressed by the Wick factor: for matching modes the reflected pairing
amplitude is `exp (-(t i + t j))`, and zero otherwise. -/
theorem euclidean_two_point_from_vacuum (i j : Fin n) (t : Fin n → ℝ) :
    ip GppCARFock.vacuum (field i (field j GppCARFock.vacuum)) *
        (Real.exp (-(t i + t j)) : ℂ) =
      if i = j then (Real.exp (-(t i + t j)) : ℂ) else 0 := by
  rw [vacuum_two_point]
  by_cases hij : i = j <;> simp [hij]

end GppVacuumTwoPoint

#print axioms GppVacuumTwoPoint.ip_vacuum
#print axioms GppVacuumTwoPoint.annihilate_create_vacuum_empty
#print axioms GppVacuumTwoPoint.vacuum_two_point
#print axioms GppVacuumTwoPoint.euclidean_two_point_from_vacuum
