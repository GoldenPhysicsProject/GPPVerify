/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeOccupationHodge
import GppVerify.RiemannHypothesis.MobiusCancellationMatrix
import Mathlib.Tactic

/-!
# Finite Möbius–Koszul cancellation on the prime occupation cube

Cutoff `1` in every channel: an occupation is a finite set `T` of
occupied prime channels, graded by `T.card`, with Möbius sign
`(-1) ^ T.card` — the sign of `μ` on the squarefree integer the
occupation names. The Koszul differential

  `(d f) T = Σ_{i ∈ T} sign i (T.erase i) * f (T.erase i)`,

with `sign i S = (-1) ^ #{j ∈ S | j < i}`, raises degree by one.

Proved here, finite and exact:

* `d_d_eq_zero`: `d ∘ d = 0`, by pairwise cancellation of the
  `(i, j)` and `(j, i)` terms (`sign_antisymm`).
* `homotopy`: with a least channel `i₀`, contraction `h` at `i₀`
  satisfies `d (h f) + h (d f) = f` pointwise. Hence
  `exact_of_nonempty`: every closed cochain is exact, in every
  degree, middle included — stronger than exactness away from the
  middle.
* Cutoff-`1` falsifier decided (`empty_not_exact`): with no
  channels the constant cochain is closed and not exact; the
  degree-`0` class survives. Exactness at cutoff `1` holds
  exactly when a channel exists. Numeric check before
  formalization: `d² = 0` at `0..4` channels, contracting
  homotopy identity at `1..4`, failure at `0`.
* `alternating_sum_powerset`: Möbius cancellation on the Boolean
  lattice, `Σ_{S ⊆ T} (-1) ^ S.card = [T = ∅]`, the squarefree
  shadow of the divisor-sum cancellation in
  `MobiusCancellationMatrix`.
* Occupation tie: `occSupport` reads a cutoff-`1`
  `PrimeOccupationHodge.Occupation` as its occupied set, and
  `shadow_support` identifies Poincaré shadow with complement, so
  shadow degrees add to the channel count (`card_add_shadow`).
-/

open Finset

namespace GppMobiusKoszul

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Koszul sign of channel `i` against occupied set `S`:
`(-1)` to the number of occupied channels below `i`. -/
def sign (i : ι) (S : Finset ι) : ℚ :=
  (-1) ^ (S.filter (· < i)).card

omit [Fintype ι] in
/-- Inserting a channel not below `i` does not change the sign. -/
theorem sign_insert_of_not_lt {i j : ι} {S : Finset ι}
    (h : ¬ j < i) :
    sign i (insert j S) = sign i S := by
  unfold sign
  rw [Finset.filter_insert]
  simp [h]

omit [Fintype ι] in
/-- Inserting a channel below `i` flips the sign. -/
theorem sign_insert_of_lt {i j : ι} {S : Finset ι}
    (hj : j ∉ S) (h : j < i) :
    sign i (insert j S) = -sign i S := by
  unfold sign
  rw [Finset.filter_insert]
  simp only [h, ↓reduceIte]
  rw [Finset.card_insert_of_notMem]
  · rw [pow_succ]
    ring
  · exact fun hjS => hj (Finset.mem_filter.1 hjS).1

omit [Fintype ι] in
/-- The sign at a least channel is `1`. -/
theorem sign_min {i₀ : ι} (hmin : ∀ i, i₀ ≤ i) (S : Finset ι) :
    sign i₀ S = 1 := by
  unfold sign
  have : S.filter (· < i₀) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact absurd (Finset.mem_filter.1 hj).2 (not_lt.2 (hmin j))
  rw [this]
  simp

/-- Pairwise sign antisymmetry: the `(i, j)` and `(j, i)` Koszul
terms cancel. -/
theorem sign_antisymm {i j : ι} {T : Finset ι}
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
    sign i (T.erase i) * sign j ((T.erase i).erase j) =
      -(sign j (T.erase j) * sign i ((T.erase j).erase i)) := by
  set A := (T.erase i).erase j with hA
  have hA' : (T.erase j).erase i = A := by
    rw [hA, Finset.erase_right_comm]
  have hiA : i ∉ A := by
    simp [hA]
  have hjA : j ∉ A := by
    simp [hA]
  have hTi : T.erase i = insert j A := by
    rw [hA]
    exact (Finset.insert_erase (Finset.mem_erase.2 ⟨hij.symm, hj⟩)).symm
  have hTj : T.erase j = insert i A := by
    rw [← hA']
    exact (Finset.insert_erase (Finset.mem_erase.2 ⟨hij, hi⟩)).symm
  rw [hTi, hTj, Finset.erase_insert hiA]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [sign_insert_of_not_lt (not_lt.2 h.le),
      sign_insert_of_lt hiA h]
    ring
  · rw [sign_insert_of_lt hjA h,
      sign_insert_of_not_lt (not_lt.2 h.le)]
    ring

/-- A cochain on the occupation cube. -/
abbrev Cochain (ι : Type*) := Finset ι → ℚ

/-- The Koszul differential: sum over occupied channels of the
signed cochain value with that channel cleared. Raises degree
by one. -/
def d (f : Cochain ι) : Cochain ι :=
  fun T => ∑ i ∈ T, sign i (T.erase i) * f (T.erase i)

/-- Contraction at channel `i₀`: clear-side homotopy. -/
def h (i₀ : ι) (f : Cochain ι) : Cochain ι :=
  fun T => if i₀ ∈ T then 0 else f (insert i₀ T)

/-- **`d² = 0`**: pairwise Möbius–Koszul cancellation. -/
theorem d_d_eq_zero (f : Cochain ι) (T : Finset ι) :
    d (d f) T = 0 := by
  unfold d
  have expand : ∀ i ∈ T,
      sign i (T.erase i) * (∑ j ∈ T.erase i,
        sign j ((T.erase i).erase j) * f ((T.erase i).erase j)) =
      ∑ j ∈ T.erase i,
        sign i (T.erase i) * sign j ((T.erase i).erase j) *
          f ((T.erase i).erase j) := by
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl expand]
  -- Reindex as a sum over ordered pairs of distinct channels.
  have hpair : (∑ i ∈ T, ∑ j ∈ T.erase i,
        sign i (T.erase i) * sign j ((T.erase i).erase j) *
          f ((T.erase i).erase j)) =
      ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          f ((T.erase p.1).erase p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ => rfl
    ext j
    simp [Finset.mem_erase, eq_comm, and_comm]
  rw [hpair]
  -- The swap involution negates every term.
  have hneg : (∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          f ((T.erase p.1).erase p.2)) =
      -∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2),
        sign p.1 (T.erase p.1) * sign p.2 ((T.erase p.1).erase p.2) *
          f ((T.erase p.1).erase p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp2, hp1⟩, fun hh => hpne hh.symm⟩
    · intro p hp q hq heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      exact ⟨(p.2, p.1),
        Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hp2, hp1⟩, fun hh => hpne hh.symm⟩,
        Prod.ext rfl rfl⟩
    · intro p hp
      obtain ⟨hpT, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpT
      have hsign := sign_antisymm hp1 hp2 hpne
      have herase : (T.erase p.2).erase p.1 = (T.erase p.1).erase p.2 :=
        Finset.erase_right_comm
      rw [herase]
      have : sign p.1 (T.erase p.1) *
            sign p.2 ((T.erase p.1).erase p.2) =
          -(sign p.2 (T.erase p.2) *
            sign p.1 ((T.erase p.1).erase p.2)) := by
        rw [herase] at hsign
        exact hsign
      rw [this]
      ring
  linarith

/-- **Contracting homotopy** at a least channel:
`d (h f) + h (d f) = f` pointwise. -/
theorem homotopy {i₀ : ι} (hmin : ∀ i, i₀ ≤ i)
    (f : Cochain ι) (T : Finset ι) :
    d (h i₀ f) T + h i₀ (d f) T = f T := by
  by_cases hT : i₀ ∈ T
  · have hh : h i₀ (d f) T = 0 := by simp [h, hT]
    rw [hh, add_zero]
    unfold d
    rw [Finset.sum_eq_single i₀]
    · have h1 : sign i₀ (T.erase i₀) = 1 := sign_min hmin _
      have h2 : h i₀ f (T.erase i₀) = f T := by
        simp [h, Finset.insert_erase hT]
      rw [h1, h2, one_mul]
    · intro i hiT hi0
      have : i₀ ∈ T.erase i :=
        Finset.mem_erase.2 ⟨fun hh => hi0 hh.symm, hT⟩
      simp [h, this]
    · exact fun hh => absurd hT hh
  · have hh : h i₀ (d f) T = d f (insert i₀ T) := by simp [h, hT]
    rw [hh]
    unfold d
    rw [Finset.sum_insert hT]
    rw [Finset.erase_insert hT, sign_min hmin T, one_mul]
    have hcancel : (∑ i ∈ T, sign i (T.erase i) * h i₀ f (T.erase i)) =
        -∑ i ∈ T, sign i ((insert i₀ T).erase i) *
          f ((insert i₀ T).erase i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hiT => ?_
      have hi0 : i ≠ i₀ := fun hh => hT (hh ▸ hiT)
      have hlt : i₀ < i := lt_of_le_of_ne (hmin i) (Ne.symm hi0)
      have herase : (insert i₀ T).erase i = insert i₀ (T.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxT⟩
        · rintro (rfl | ⟨hxi, hxT⟩)
          · exact ⟨hi0.symm, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxT⟩
      have hi0erase : i₀ ∉ T.erase i :=
        fun hh => hT (Finset.mem_erase.1 hh).2
      rw [herase, sign_insert_of_lt hi0erase hlt,
        show h i₀ f (T.erase i) = f (insert i₀ (T.erase i)) from by
          simp [h, hi0erase]]
      ring
    rw [hcancel]
    abel

/-- **Exactness in every degree** when a channel exists: every
closed cochain is exact. In particular exact away from the
middle degree, and at the middle degree as well. -/
theorem exact_of_nonempty [Nonempty ι] (f : Cochain ι)
    (hf : ∀ T, d f T = 0) : ∃ g, ∀ T, f T = d g T := by
  -- A least channel exists in a finite nonempty linear order.
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) id
    Finset.univ_nonempty
  refine ⟨h i₀ f, fun T => ?_⟩
  have hmin' : ∀ i, i₀ ≤ i := fun i => hmin i (Finset.mem_univ i)
  have hhom := homotopy (ι := ι) hmin' f T
  have hh : h i₀ (d f) T = 0 := by simp [h, hf]
  rw [hh, add_zero] at hhom
  exact hhom.symm

omit [Fintype ι] in
/-- **Cutoff-`1` falsifier decided:** with no channels, the
constant cochain is closed and not exact. -/
theorem empty_not_exact [IsEmpty ι] :
    (∀ T : Finset ι, d (fun _ => 1) T = 0) ∧
      ¬ ∃ g : Cochain ι, ∀ T, (fun _ => (1 : ℚ)) T = d g T := by
  constructor
  · intro T
    have : T = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i _ => IsEmpty.false i)
    simp [d, this]
  · rintro ⟨g, hg⟩
    have := hg ∅
    simp [d] at this

/-- Möbius sign of an occupation: `(-1)` to the degree. -/
def mobiusSign (T : Finset ι) : ℚ := (-1) ^ T.card

omit [Fintype ι] in
/-- **Möbius cancellation on the Boolean lattice:**
`Σ_{S ⊆ T} (-1) ^ S.card = [T = ∅]`. -/
theorem alternating_sum_powerset (T : Finset ι) :
    ∑ S ∈ T.powerset, mobiusSign S = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction with
  | empty => simp [mobiusSign]
  | insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hsum : ∑ S ∈ T.powerset.image (insert a), mobiusSign S =
          -∑ S ∈ T.powerset, mobiusSign S := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S :=
            fun hh => ha ((Finset.mem_powerset.1 hS) hh)
          unfold mobiusSign
          rw [Finset.card_insert_of_notMem haS, pow_succ]
          ring
        · intro S hS S' hS' heq
          have haS : a ∉ S :=
            fun hh => ha ((Finset.mem_powerset.1 hS) hh)
          have haS' : a ∉ S' :=
            fun hh => ha ((Finset.mem_powerset.1 hS') hh)
          have := congrArg (Finset.erase · a) heq
          simpa [Finset.erase_insert haS, Finset.erase_insert haS'] using this
      rw [hsum]
      simp [Finset.insert_ne_empty]
    · apply Finset.disjoint_left.2
      intro S hS hS'
      obtain ⟨S', hS'T, rfl⟩ := Finset.mem_image.1 hS'
      exact ha ((Finset.mem_powerset.1 hS) (Finset.mem_insert_self a S'))

/-- Occupied channels of a cutoff-`1` occupation. -/
def occSupport (m : GppPrimeOccupationHodge.Occupation (ι := ι) (fun _ => 1)) :
    Finset ι :=
  Finset.univ.filter (fun i => (m i).val = 1)

/-- Poincaré shadow at cutoff `1` is complement of the occupied
set. -/
theorem shadow_support
    (m : GppPrimeOccupationHodge.Occupation (ι := ι) (fun _ => 1)) :
    occSupport (GppPrimeOccupationHodge.shadow (fun _ => 1) m) =
      Finset.univ \ occSupport m := by
  ext i
  simp only [occSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  have hm : (m i).val ≤ 1 :=
    Nat.lt_succ_iff.mp (m i).isLt
  unfold GppPrimeOccupationHodge.shadow
  simp only
  omega

/-- Shadow degrees add to the channel count: degree `k` pairs
with degree `|ι| - k` across the middle. -/
theorem card_add_shadow
    (m : GppPrimeOccupationHodge.Occupation (ι := ι) (fun _ => 1)) :
    (occSupport m).card +
      (occSupport (GppPrimeOccupationHodge.shadow (fun _ => 1) m)).card =
      Fintype.card ι := by
  rw [shadow_support]
  have hcompl : (Finset.univ \ occSupport m) = (occSupport m)ᶜ := rfl
  rw [hcompl]
  exact Finset.card_add_card_compl (occSupport m)

end GppMobiusKoszul

#print axioms GppMobiusKoszul.d_d_eq_zero
#print axioms GppMobiusKoszul.homotopy
#print axioms GppMobiusKoszul.exact_of_nonempty
#print axioms GppMobiusKoszul.empty_not_exact
#print axioms GppMobiusKoszul.alternating_sum_powerset
#print axioms GppMobiusKoszul.card_add_shadow
