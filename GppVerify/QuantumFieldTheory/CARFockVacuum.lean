/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.StandardModel.PauliExclusion
import Mathlib.Tactic

/-!
# CAR n-mode Fock space and vacuum uniqueness

Trunk span 3 of the formalization pipeline (Daniel, 2026-12-11: Euclidean
trunk first; generalized CAR/Fock on the trunk), extending the two-mode
Pauli exclusion theorem (#805, `PauliExclusion`) to all `n` modes.

The Fock space is concrete: functions on occupation configurations
`Finset (Fin n)`. Creation `create i` inserts mode `i` with the fermionic
sign `(-1) ^ #{j ∈ s | j < i}`; annihilation `annihilate i` removes it with
the same sign. Proved here, pointwise on configurations:

* `create_sq_zero` — creating the same mode twice vanishes (Pauli, all `n`);
* `annihilate_sq_zero` — annihilating twice vanishes;
* `car_diagonal` — `create i ∘ annihilate i + annihilate i ∘ create i = id`,
  the canonical anticommutation relation on the diagonal;
* `numberOp_eq_create_annihilate` and `numberOp_idempotent` — the occupation
  number of a mode is `create i ∘ annihilate i` and is a projection;
* `annihilate_vacuum` — every annihilation operator kills the vacuum;
* `vacuum_unique` — a vector killed by every annihilation operator is a
  scalar multiple of the vacuum.
-/

namespace GppCARFock

variable {n : ℕ}

/-- The fermionic sign of inserting mode `i` into configuration `s`:
`(-1)` to the number of occupied modes below `i`. -/
noncomputable def sign (s : Finset (Fin n)) (i : Fin n) : ℂ :=
  (-1) ^ (s.filter (· < i)).card

theorem sign_ne_zero (s : Finset (Fin n)) (i : Fin n) : sign s i ≠ 0 := by
  simp [sign]

theorem sign_sq (s : Finset (Fin n)) (i : Fin n) : sign s i * sign s i = 1 := by
  rw [sign, ← pow_add]
  simp

/-- Creation operator for mode `i` on the n-mode Fock space
`Finset (Fin n) → ℂ`. -/
noncomputable def create (i : Fin n) (f : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  fun s => if i ∈ s then sign (s.erase i) i * f (s.erase i) else 0

/-- Annihilation operator for mode `i`. -/
noncomputable def annihilate (i : Fin n) (f : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  fun s => if i ∈ s then 0 else sign s i * f (insert i s)

/-- The vacuum: the empty configuration with amplitude one. -/
noncomputable def vacuum : Finset (Fin n) → ℂ :=
  fun s => if s = ∅ then 1 else 0

/-- The occupation-number operator of mode `i`. -/
noncomputable def numberOp (i : Fin n) (f : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  fun s => if i ∈ s then f s else 0

/-- **Pauli exclusion, all n modes:** creating the same mode twice vanishes. -/
theorem create_sq_zero (i : Fin n) (f : Finset (Fin n) → ℂ) :
    create i (create i f) = 0 := by
  funext s
  simp only [create, Pi.zero_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi, if_neg (Finset.notMem_erase i s), mul_zero]
  · rw [if_neg hi]

/-- Annihilating the same mode twice vanishes. -/
theorem annihilate_sq_zero (i : Fin n) (f : Finset (Fin n) → ℂ) :
    annihilate i (annihilate i f) = 0 := by
  funext s
  simp only [annihilate, Pi.zero_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
  · rw [if_neg hi, if_pos (Finset.mem_insert_self i s), mul_zero]

/-- **The CAR diagonal:** `create i ∘ annihilate i + annihilate i ∘ create i`
is the identity. -/
theorem car_diagonal (i : Fin n) (f : Finset (Fin n) → ℂ) (s : Finset (Fin n)) :
    create i (annihilate i f) s + annihilate i (create i f) s = f s := by
  by_cases hi : i ∈ s
  · have h1 : create i (annihilate i f) s = f s := by
      simp only [create, annihilate]
      rw [if_pos hi, if_neg (Finset.notMem_erase i s),
        Finset.insert_erase hi]
      have := sign_sq (s.erase i) i
      calc sign (s.erase i) i * (sign (s.erase i) i * f s)
          = (sign (s.erase i) i * sign (s.erase i) i) * f s := by ring
        _ = f s := by rw [this, one_mul]
    have h2 : annihilate i (create i f) s = 0 := by
      simp only [annihilate]
      rw [if_pos hi]
    rw [h1, h2, add_zero]
  · have h1 : create i (annihilate i f) s = 0 := by
      simp only [create]
      rw [if_neg hi]
    have h2 : annihilate i (create i f) s = f s := by
      simp only [annihilate, create]
      rw [if_neg hi, if_pos (Finset.mem_insert_self i s),
        Finset.erase_insert hi]
      have := sign_sq s i
      calc sign s i * (sign s i * f s)
          = (sign s i * sign s i) * f s := by ring
        _ = f s := by rw [this, one_mul]
    rw [h1, h2, zero_add]

/-- The occupation number of a mode is creation after annihilation. -/
theorem numberOp_eq_create_annihilate (i : Fin n) (f : Finset (Fin n) → ℂ) :
    numberOp i f = create i (annihilate i f) := by
  funext s
  by_cases hi : i ∈ s
  · have h := car_diagonal i f s
    have h2 : annihilate i (create i f) s = 0 := by
      simp only [annihilate]
      rw [if_pos hi]
    rw [h2, add_zero] at h
    simp only [numberOp]
    rw [if_pos hi]
    exact h.symm
  · simp only [numberOp, create]
    rw [if_neg hi, if_neg hi]

/-- The occupation number is a projection: eigenvalues only `0` and `1`. -/
theorem numberOp_idempotent (i : Fin n) (f : Finset (Fin n) → ℂ) :
    numberOp i (numberOp i f) = numberOp i f := by
  funext s
  simp only [numberOp]
  by_cases hi : i ∈ s <;> simp [hi]

/-- Every annihilation operator kills the vacuum. -/
theorem annihilate_vacuum (i : Fin n) : annihilate i vacuum = 0 := by
  funext s
  simp only [annihilate, Pi.zero_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
  · rw [if_neg hi]
    simp [vacuum, Finset.insert_ne_empty]

/-- **Vacuum uniqueness:** a vector killed by every annihilation operator is
a scalar multiple of the vacuum. -/
theorem vacuum_unique {f : Finset (Fin n) → ℂ}
    (hf : ∀ i : Fin n, annihilate i f = 0) :
    f = fun s => f ∅ * vacuum s := by
  funext s
  by_cases hs : s = ∅
  · rw [hs]
    simp [vacuum]
  · obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty hs
    have h := congrFun (hf i) (s.erase i)
    simp only [annihilate, Pi.zero_apply] at h
    rw [if_neg (Finset.notMem_erase i s), Finset.insert_erase hi] at h
    have hfs : f s = 0 := by
      rcases mul_eq_zero.mp h with hsign | hfs
      · exact absurd hsign (sign_ne_zero _ _)
      · exact hfs
    rw [hfs]
    simp [vacuum, hs]


/-- Erasing a smaller occupied mode flips the sign of a larger mode. -/
theorem sign_erase_of_lt {i j : Fin n} (hij : i < j) {s : Finset (Fin n)}
    (hi : i ∈ s) : sign (s.erase i) j = -sign s j := by
  have hcard : ((s.erase i).filter (· < j)).card + 1 = (s.filter (· < j)).card := by
    rw [Finset.filter_erase]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hij⟩)
  unfold sign
  rw [← hcard, pow_succ]
  ring

/-- Erasing a larger mode does not change the sign of a smaller mode. -/
theorem sign_erase_of_gt {i j : Fin n} (hij : i < j) (s : Finset (Fin n)) :
    sign (s.erase j) i = sign s i := by
  unfold sign
  congr 2
  rw [Finset.filter_erase]
  exact Finset.erase_eq_of_notMem (by simp [not_lt.mpr hij.le])

/-- **Off-diagonal CAR, creation:** distinct modes anticommute,
`create i ∘ create j + create j ∘ create i = 0` for `i ≠ j`. -/
theorem create_create_anticommute {i j : Fin n} (hij : i ≠ j)
    (f : Finset (Fin n) → ℂ) (s : Finset (Fin n)) :
    create i (create j f) s + create j (create i f) s = 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      have hij' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      simp only [create]
      rw [if_pos hi, if_pos hji, if_pos hj, if_pos hij',
        Finset.erase_right_comm]
      rcases lt_or_gt_of_ne hij with h | h
      · have h1 : sign ((s.erase i).erase j) i = sign (s.erase i) i :=
          sign_erase_of_gt h (s.erase i)
        have h2 : sign ((s.erase j).erase i) j = -sign (s.erase j) j :=
          sign_erase_of_lt h hij'
        rw [Finset.erase_right_comm] at h1
        rw [h1, h2]
        ring
      · have h1 : sign ((s.erase j).erase i) j = sign (s.erase j) j :=
          sign_erase_of_gt h (s.erase j)
        have h2 : sign ((s.erase i).erase j) i = -sign (s.erase i) i :=
          sign_erase_of_lt h hji
        rw [Finset.erase_right_comm] at h2
        rw [h1, h2]
        ring
    · simp only [create]
      rw [if_pos hi, if_neg (fun h => hj (Finset.mem_of_mem_erase h)),
        if_neg hj, mul_zero, add_zero]
  · simp only [create]
    rw [if_neg hi, zero_add]
    by_cases hj : j ∈ s
    · rw [if_pos hj, if_neg (fun h => hi (Finset.mem_of_mem_erase h)), mul_zero]
    · rw [if_neg hj]

/-- **Off-diagonal CAR, annihilation:** distinct modes anticommute,
`annihilate i ∘ annihilate j + annihilate j ∘ annihilate i = 0` for `i ≠ j`. -/
theorem annihilate_annihilate_anticommute {i j : Fin n} (hij : i ≠ j)
    (f : Finset (Fin n) → ℂ) (s : Finset (Fin n)) :
    annihilate i (annihilate j f) s + annihilate j (annihilate i f) s = 0 := by
  by_cases hi : i ∈ s
  · simp only [annihilate]
    rw [if_pos hi, zero_add]
    by_cases hj : j ∈ s
    · rw [if_pos hj]
    · rw [if_neg hj, if_pos (Finset.mem_insert.mpr (Or.inr hi)), mul_zero]
  · by_cases hj : j ∈ s
    · simp only [annihilate]
      rw [if_pos hj, add_zero, if_neg hi,
        if_pos (Finset.mem_insert.mpr (Or.inr hj)), mul_zero]
    · have hji : j ∉ insert i s := by
        simp [Finset.mem_insert, Ne.symm hij, hj]
      have hij' : i ∉ insert j s := by
        simp [Finset.mem_insert, hij, hi]
      simp only [annihilate]
      rw [if_neg hi, if_neg hji, if_neg hj, if_neg hij',
        Finset.insert_comm i j s]
      rcases lt_or_gt_of_ne hij with h | h
      · have hsign : sign (insert i s) j = -sign s j := by
          have := sign_erase_of_lt h (s := insert i s) (Finset.mem_insert_self i s)
          rw [Finset.erase_insert hi] at this
          have := congrArg Neg.neg this
          simpa using this.symm
        have hsign2 : sign (insert j s) i = sign s i := by
          have := sign_erase_of_gt h (insert j s)
          rw [Finset.erase_insert hj] at this
          exact this.symm
        rw [hsign, hsign2]
        ring
      · have hsign : sign (insert j s) i = -sign s i := by
          have := sign_erase_of_lt h (s := insert j s) (Finset.mem_insert_self j s)
          rw [Finset.erase_insert hj] at this
          have := congrArg Neg.neg this
          simpa using this.symm
        have hsign2 : sign (insert i s) j = sign s j := by
          have := sign_erase_of_gt h (insert i s)
          rw [Finset.erase_insert hi] at this
          exact this.symm
        rw [hsign, hsign2]
        ring

/-- **Off-diagonal CAR, mixed:** `annihilate i ∘ create j + create j ∘
annihilate i = 0` for `i ≠ j`. -/
theorem annihilate_create_anticommute {i j : Fin n} (hij : i ≠ j)
    (f : Finset (Fin n) → ℂ) (s : Finset (Fin n)) :
    annihilate i (create j f) s + create j (annihilate i f) s = 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have hji : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      simp only [annihilate, create]
      rw [if_pos hi, if_pos hj, if_pos hji, mul_zero, add_zero]
    · simp only [annihilate, create]
      rw [if_pos hi, if_neg hj, add_zero]
  · by_cases hj : j ∈ s
    · have hji : j ∈ insert i s := Finset.mem_insert.mpr (Or.inr hj)
      have hij' : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      have herase : (insert i s).erase j = insert i (s.erase j) := by
        ext x
        by_cases hxj : x = j
        · simp [hxj, Ne.symm hij]
        · by_cases hxi : x = i
          · simp [hxi, hxj, hij]
          · simp [Finset.mem_erase, Finset.mem_insert, hxj, hxi]
      simp only [annihilate, create]
      rw [if_neg hi, if_pos hji, herase, if_pos hj, if_neg hij']
      rcases lt_or_gt_of_ne hij with h | h
      · have hsign : sign (insert i (s.erase j)) j = -sign (s.erase j) j := by
          have := sign_erase_of_lt h (s := insert i (s.erase j))
            (Finset.mem_insert_self i (s.erase j))
          rw [Finset.erase_insert hij'] at this
          have := congrArg Neg.neg this
          simpa using this.symm
        rw [hsign, sign_erase_of_gt h s]
        ring
      · have hsign : sign (insert i (s.erase j)) j = sign (s.erase j) j := by
          have := sign_erase_of_gt h (insert i (s.erase j))
          rw [Finset.erase_insert hij'] at this
          exact this.symm
        rw [hsign, sign_erase_of_lt h hj]
        ring
    · have hji : j ∉ insert i s := by
        simp [Finset.mem_insert, Ne.symm hij, hj]
      simp only [annihilate, create]
      rw [if_neg hi, if_neg hji, mul_zero, if_neg hj, add_zero]

end GppCARFock

#print axioms GppCARFock.create_sq_zero
#print axioms GppCARFock.annihilate_sq_zero
#print axioms GppCARFock.car_diagonal
#print axioms GppCARFock.numberOp_eq_create_annihilate
#print axioms GppCARFock.numberOp_idempotent
#print axioms GppCARFock.annihilate_vacuum
#print axioms GppCARFock.vacuum_unique
#print axioms GppCARFock.create_create_anticommute
#print axioms GppCARFock.annihilate_annihilate_anticommute
#print axioms GppCARFock.annihilate_create_anticommute
