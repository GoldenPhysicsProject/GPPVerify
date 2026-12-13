/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.VacuumTwoPoint
import Mathlib.Tactic

/-!
# Wightman-facing structure: branch span 3

Two closures. First, the formal link end to end: the dressed vacuum
expectation of branch span 2 is stated as an equation against span 4's
reflection form itself — the reflection form's kernel entry at matching
modes is the dressed vacuum expectation, and the form is span 4's squared
norm. Second, Wightman-facing structure on the finite Fock space: the
field anticommutator `{field i, field j} = 2 δᵢⱼ` pointwise from the CAR,
and vacuum cyclicity at one-particle level: the states `field i vacuum`
are orthonormal.
-/

namespace GppWightmanStructure

open Complex Finset

variable {n : ℕ}

/-- **Formal link, kernel entry.** Span 4's reflection-form kernel entry
at matching modes is exactly the dressed vacuum expectation of span 2. -/
theorem reflection_kernel_eq_dressed_expectation (i : Fin n)
    (t : Fin n → ℝ) :
    (Real.exp (-(t i + t i)) : ℂ) =
      GppVacuumTwoPoint.ip GppCARFock.vacuum
        (GppVacuumTwoPoint.field i
          (GppVacuumTwoPoint.field i GppCARFock.vacuum)) *
        (Real.exp (-(t i + t i)) : ℂ) := by
  rw [GppVacuumTwoPoint.vacuum_two_point]
  simp

/-- **Formal link, the form.** Span 4's reflection form, with its kernel
entries identified as dressed vacuum expectations at matching modes, is
the squared norm of span 4's theorem — invoked, not restated. -/
theorem reflection_form_formal_link (t : Fin n → ℝ) (c : Fin n → ℂ) :
    (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ)) =
      (starRingEnd ℂ) (∑ i, c i * (Real.exp (-t i) : ℂ)) *
        (∑ i, c i * (Real.exp (-t i) : ℂ)) ∧
    ∀ i : Fin n, (Real.exp (-(t i + t i)) : ℂ) =
      GppVacuumTwoPoint.ip GppCARFock.vacuum
        (GppVacuumTwoPoint.field i
          (GppVacuumTwoPoint.field i GppCARFock.vacuum)) *
        (Real.exp (-(t i + t i)) : ℂ) :=
  ⟨GppReflectionPositivity.free_field_reflection_form_eq_norm_sq t c,
   fun i => reflection_kernel_eq_dressed_expectation i t⟩

/-- One-particle states from the vacuum: `field i vacuum = create i
vacuum`, annihilation contributing nothing. -/
theorem field_vacuum (i : Fin n) :
    GppVacuumTwoPoint.field i GppCARFock.vacuum =
      GppCARFock.create i GppCARFock.vacuum := by
  funext s
  simp [GppVacuumTwoPoint.field, GppCARFock.annihilate_vacuum]

/-- **Vacuum cyclicity, one-particle level.** The one-particle states are
orthonormal: `⟨field i vacuum, field j vacuum⟩ = δᵢⱼ`. -/
theorem one_particle_orthonormal (i j : Fin n) :
    GppVacuumTwoPoint.ip (GppVacuumTwoPoint.field i GppCARFock.vacuum)
        (GppVacuumTwoPoint.field j GppCARFock.vacuum) =
      if i = j then 1 else 0 := by
  rw [field_vacuum, field_vacuum]
  unfold GppVacuumTwoPoint.ip
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single {i}]
    · simp [GppCARFock.create, GppCARFock.vacuum, GppCARFock.sign]
    · intro s _ hs
      by_cases hi : i ∈ s
      · have hne : s.erase i ≠ ∅ := by
          intro h
          apply hs
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hxi
            have : x ∈ s.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
            rw [h] at this
            exact Finset.notMem_empty x this
          · intro hx
            rw [hx]
            exact hi
        simp [GppCARFock.create, GppCARFock.vacuum, hi, hne]
      · simp [GppCARFock.create, hi]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · have h1 : s.erase i ≠ ∅ := by
          intro h
          have : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
          rw [h] at this
          exact Finset.notMem_empty j this
        simp [GppCARFock.create, GppCARFock.vacuum, hi, h1]
      · simp [GppCARFock.create, hj]
    · simp [GppCARFock.create, hi]

/-- Creation is additive in the state. -/
theorem create_add (i : Fin n) (f g : Finset (Fin n) → ℂ)
    (s : Finset (Fin n)) :
    GppCARFock.create i (fun t => f t + g t) s =
      GppCARFock.create i f s + GppCARFock.create i g s := by
  simp only [GppCARFock.create]
  split <;> simp [mul_add]

/-- Annihilation is additive in the state. -/
theorem annihilate_add (i : Fin n) (f g : Finset (Fin n) → ℂ)
    (s : Finset (Fin n)) :
    GppCARFock.annihilate i (fun t => f t + g t) s =
      GppCARFock.annihilate i f s + GppCARFock.annihilate i g s := by
  simp only [GppCARFock.annihilate]
  split <;> simp [mul_add]

/-- **Field anticommutator.** `{field i, field j} = 2 δᵢⱼ` pointwise,
from the CAR diagonal and off-diagonal relations. -/
theorem field_anticommutator (i j : Fin n) (f : Finset (Fin n) → ℂ)
    (s : Finset (Fin n)) :
    GppVacuumTwoPoint.field i (GppVacuumTwoPoint.field j f) s +
      GppVacuumTwoPoint.field j (GppVacuumTwoPoint.field i f) s =
      if i = j then 2 * f s else 0 := by
  have expand : ∀ a b : Fin n,
      GppVacuumTwoPoint.field a (GppVacuumTwoPoint.field b f) s =
        GppCARFock.create a (GppCARFock.create b f) s +
        GppCARFock.create a (GppCARFock.annihilate b f) s +
        (GppCARFock.annihilate a (GppCARFock.create b f) s +
        GppCARFock.annihilate a (GppCARFock.annihilate b f) s) := by
    intro a b
    have hfield : GppVacuumTwoPoint.field b f =
        fun t => GppCARFock.create b f t + GppCARFock.annihilate b f t := rfl
    simp only [GppVacuumTwoPoint.field]
    rw [hfield, create_add, annihilate_add]
    ring
  rw [expand i j, expand j i]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hcc : GppCARFock.create i (GppCARFock.create i f) s = 0 := by
      have h := congrFun (GppCARFock.create_sq_zero (n := n) i f) s
      simpa using h
    have haa : GppCARFock.annihilate i (GppCARFock.annihilate i f) s = 0 := by
      have h := congrFun (GppCARFock.annihilate_sq_zero (n := n) i f) s
      simpa using h
    have hcar := GppCARFock.car_diagonal i f s
    linear_combination 2 * hcar + 2 * hcc + 2 * haa
  · rw [if_neg hij]
    have hcc := GppCARFock.create_create_anticommute hij f s
    have haa := GppCARFock.annihilate_annihilate_anticommute hij f s
    have hac1 := GppCARFock.annihilate_create_anticommute hij f s
    have hac2 := GppCARFock.annihilate_create_anticommute (Ne.symm hij) f s
    linear_combination hcc + haa + hac1 + hac2

end GppWightmanStructure

#print axioms GppWightmanStructure.reflection_kernel_eq_dressed_expectation
#print axioms GppWightmanStructure.reflection_form_formal_link
#print axioms GppWightmanStructure.field_vacuum
#print axioms GppWightmanStructure.one_particle_orthonormal
#print axioms GppWightmanStructure.field_anticommutator
