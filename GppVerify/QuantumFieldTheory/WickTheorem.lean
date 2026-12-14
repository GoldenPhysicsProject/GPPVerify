/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.VacuumCyclicity
import Mathlib.Tactic

/-!
# Wick's theorem, finite form

Branch span 5. The vacuum expectation of a four-field product is the
signed sum over pairings of two-point functions:
`⟨φa φb φc φd⟩ = δab δcd - δac δbd + δad δbc`, computed from the
concrete operators. With the two-point function (branch span 2) this is
the free field's correlation structure determined by pairings alone.
The one- and three-point vacuum expectations vanish.
-/

namespace GppWickTheorem

open Finset

variable {n : ℕ}


theorem pair_ne_singleton {x y z : Fin n} (h : x ≠ y) :
    ({x, y} : Finset (Fin n)) ≠ {z} := by
  intro he
  have hc := congrArg Finset.card he
  simp [Finset.card_insert_of_notMem, h] at hc

theorem triple_ne_singleton {x y z w : Fin n} (h : x ≠ y) :
    ({x, y, z} : Finset (Fin n)) ≠ {w} := by
  intro he
  have hc := congrArg Finset.card he
  simp only [Finset.card_singleton] at hc
  have h2 : 2 ≤ ({x, y, z} : Finset (Fin n)).card := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ {x, y, z} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      tauto
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem (by simp [h]),
      Finset.card_singleton] at this
  omega

theorem erase_pair {x y : Fin n} (h : x ≠ y) :
    ({x, y} : Finset (Fin n)).erase y = {x} := by
  ext t
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hyt, htx | hty⟩
    · exact htx
    · exact absurd hty hyt
  · intro htx
    subst htx
    exact ⟨h, Or.inl rfl⟩

/-- Two-point function restated as pairing. -/
theorem two_point_pairing (a b : Fin n) :
    GppVacuumTwoPoint.ip GppCARFock.vacuum
      (GppVacuumTwoPoint.field a (GppVacuumTwoPoint.field b
        GppCARFock.vacuum)) =
      if a = b then 1 else 0 :=
  GppVacuumTwoPoint.vacuum_two_point a b

/-- One field: vacuum expectation vanishes. -/
theorem one_point_vanishes (a : Fin n) :
    GppVacuumTwoPoint.ip GppCARFock.vacuum
      (GppVacuumTwoPoint.field a GppCARFock.vacuum) = 0 := by
  rw [GppVacuumTwoPoint.ip_vacuum]
  simp [GppVacuumTwoPoint.field, GppCARFock.create, GppCARFock.annihilate,
    GppCARFock.vacuum]

/-- Three fields: vacuum expectation vanishes. -/
theorem three_point_vanishes (a b c : Fin n) :
    GppVacuumTwoPoint.ip GppCARFock.vacuum
      (GppVacuumTwoPoint.field a (GppVacuumTwoPoint.field b
        (GppVacuumTwoPoint.field c GppCARFock.vacuum))) = 0 := by
  rw [GppVacuumTwoPoint.ip_vacuum]
  simp only [GppVacuumTwoPoint.field, GppCARFock.create,
    GppCARFock.annihilate, GppCARFock.vacuum, GppCARFock.sign]
  split_ifs <;> simp_all [Finset.erase_eq_empty_iff, Finset.filter_singleton, Finset.card_insert_of_notMem, pair_ne_singleton, triple_ne_singleton, erase_pair] <;> (try split_ifs) <;> (try simp_all [Finset.mem_insert, Finset.mem_singleton]) <;> (try norm_num) <;> (try omega) <;> aesop

set_option maxHeartbeats 1600000 in
/-- **Wick's theorem, four-point finite form.** Signed sum over the
three pairings of two-point functions. -/
theorem four_point_wick (a b c d : Fin n) :
    GppVacuumTwoPoint.ip GppCARFock.vacuum
      (GppVacuumTwoPoint.field a (GppVacuumTwoPoint.field b
        (GppVacuumTwoPoint.field c (GppVacuumTwoPoint.field d
          GppCARFock.vacuum)))) =
      (if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) -
      (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) +
      (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0) := by
  rw [GppVacuumTwoPoint.ip_vacuum]
  simp only [GppVacuumTwoPoint.field, GppCARFock.create,
    GppCARFock.annihilate, GppCARFock.vacuum, GppCARFock.sign]
  split_ifs <;> simp_all [Finset.erase_eq_empty_iff, Finset.filter_singleton, Finset.card_insert_of_notMem, pair_ne_singleton, triple_ne_singleton, erase_pair] <;> (try split_ifs) <;> (try simp_all [Finset.mem_insert, Finset.mem_singleton]) <;> (try norm_num) <;> (try omega) <;> aesop

end GppWickTheorem

#print axioms GppWickTheorem.two_point_pairing
#print axioms GppWickTheorem.one_point_vanishes
#print axioms GppWickTheorem.three_point_vanishes
#print axioms GppWickTheorem.four_point_wick
