/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.WightmanStructure
import Mathlib.Tactic

/-!
# Vacuum cyclicity on the finite Fock space

Branch span 4. Every configuration of the finite Fock space is reached
from the vacuum by a product of creation operators, up to a nonzero
sign: the vacuum is cyclic for the field algebra. Together with vacuum
uniqueness (trunk span 3), one-particle orthonormality and the field
anticommutator (branch span 3), this completes the Wightman-facing
structure of the finite free field.
-/

namespace GppVacuumCyclicity

open Finset

variable {n : ℕ}

/-- Basis configuration state. -/
noncomputable def basis (s : Finset (Fin n)) : Finset (Fin n) → ℂ :=
  fun t => if t = s then 1 else 0

/-- Scaled basis configuration state. -/
noncomputable def scaledBasis (c : ℂ) (s : Finset (Fin n)) :
    Finset (Fin n) → ℂ :=
  fun t => if t = s then c else 0

theorem vacuum_eq_basis : GppCARFock.vacuum = basis (∅ : Finset (Fin n)) := by
  funext t
  simp [basis, GppCARFock.vacuum, eq_comm]

/-- Creation on a scaled basis state inserts the mode, with sign. -/
theorem create_scaledBasis {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s)
    (c : ℂ) :
    GppCARFock.create a (scaledBasis c s) =
      scaledBasis (GppCARFock.sign s a * c) (insert a s) := by
  funext t
  simp only [GppCARFock.create, scaledBasis]
  by_cases ht : a ∈ t
  · rw [if_pos ht]
    by_cases hts : t.erase a = s
    · have ht2 : t = insert a s := by
        rw [← hts]
        exact (Finset.insert_erase ht).symm
      rw [if_pos hts, if_pos ht2, hts]
    · have ht2 : t ≠ insert a s := by
        intro h
        apply hts
        rw [h]
        exact Finset.erase_insert ha
      rw [if_neg hts, if_neg ht2, mul_zero]
  · rw [if_neg ht]
    have ht2 : t ≠ insert a s := by
      intro h
      apply ht
      rw [h]
      exact Finset.mem_insert_self a s
    rw [if_neg ht2]

/-- **Vacuum cyclicity.** Every configuration is a creation-operator
product on the vacuum, up to a nonzero coefficient. -/
theorem vacuum_cyclic (s : Finset (Fin n)) :
    ∃ (ops : List (Fin n)) (c : ℂ), c ≠ 0 ∧
      ops.foldr (fun a f => GppCARFock.create a f) GppCARFock.vacuum =
        scaledBasis c s := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨[], 1, one_ne_zero, ?_⟩
    funext t
    simp [scaledBasis, GppCARFock.vacuum, eq_comm]
  | insert a s ha ih =>
    obtain ⟨ops, c, hc, hprod⟩ := ih
    refine ⟨a :: ops, GppCARFock.sign s a * c,
      mul_ne_zero (GppCARFock.sign_ne_zero s a) hc, ?_⟩
    simp only [List.foldr_cons]
    rw [hprod]
    exact create_scaledBasis ha c

/-- Every state is a finite combination of configurations, each cyclic
from the vacuum: the field algebra orbit of the vacuum spans. -/
theorem state_eq_sum_basis (f : Finset (Fin n) → ℂ) (t : Finset (Fin n)) :
    f t = ∑ s : Finset (Fin n), scaledBasis (f s) s t := by
  rw [Finset.sum_eq_single t]
  · simp [scaledBasis]
  · intro s _ hst
    simp [scaledBasis, Ne.symm hst]
  · simp

end GppVacuumCyclicity

#print axioms GppVacuumCyclicity.vacuum_eq_basis
#print axioms GppVacuumCyclicity.create_scaledBasis
#print axioms GppVacuumCyclicity.vacuum_cyclic
#print axioms GppVacuumCyclicity.state_eq_sum_basis
