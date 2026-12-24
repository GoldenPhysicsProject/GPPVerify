/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic
import GppVerify.RiemannHypothesis.PrimeReturnNorm

/-!
# Return product conjecture, finite layer

Conjecture tried straight in Lean: a finite set of prime return
ratios multiplies to one exactly on the line, reciprocal under
shadow, and a shifted control moves the locus by exactly its
shift. Lean decides.
-/

namespace GppReturnProduct

open GppPrimeReturn Finset

theorem returnRatio_shadow_mul (p σ : ℝ) :
    returnRatio p σ * returnRatio p (1 - σ) = 1 := by
  unfold returnRatio
  rw [← Real.exp_add]
  have : (1 / 2 - σ) * Real.log p +
      (1 / 2 - (1 - σ)) * Real.log p = 0 := by ring
  rw [this, Real.exp_zero]

theorem returnRatio_shift_eq_one_iff {p σ θ : ℝ}
    (hp : 1 < p) :
    returnRatio p (σ - θ) = 1 ↔ σ = 1 / 2 + θ :=
  by
  rw [returnRatio_eq_one_iff hp]
  constructor <;> intro h <;> linarith

theorem prod_returnRatio_eq_one_iff {s : Finset ℝ} {σ : ℝ}
    (hs : ∀ p ∈ s, 1 < p) (hne : s.Nonempty) :
    (∏ p ∈ s, returnRatio p σ) = 1 ↔ σ = 1 / 2 := by
  constructor
  · intro h
    by_contra hσ
    rcases lt_or_gt_of_ne hσ with hlt | hgt
    · have hprod : 1 < ∏ p ∈ s, returnRatio p σ := by
        apply Finset.one_lt_prod
        · intro p hp
          exact le_of_lt (returnRatio_pos p σ)
        · obtain ⟨p, hp⟩ := hne
          exact ⟨p, hp, returnRatio_gt_one (hs p hp) hlt⟩
      linarith
    · have hprod : ∏ p ∈ s, returnRatio p σ < 1 := by
        apply Finset.prod_lt_one
        · intro p hp
          exact le_of_lt (returnRatio_pos p σ)
        · intro p hp
          exact le_of_lt (returnRatio_lt_one (hs p hp) hgt)
        · obtain ⟨p, hp⟩ := hne
          exact ⟨p, hp, returnRatio_lt_one (hs p hp) hgt⟩
      linarith
  · intro h
    rw [h]
    apply Finset.prod_eq_one
    intro p hp
    exact (returnRatio_eq_one_iff (hs p hp)).2 rfl

end GppReturnProduct

#print axioms GppReturnProduct.returnRatio_shadow_mul
#print axioms GppReturnProduct.returnRatio_shift_eq_one_iff
#print axioms GppReturnProduct.prod_returnRatio_eq_one_iff

namespace GppEquatorWeight

def equatorWeight (σ γ : ℝ) : ℝ := σ * (1 - σ) + γ ^ 2

theorem equatorWeight_le (σ γ : ℝ) :
    equatorWeight σ γ ≤ equatorWeight (1 / 2) γ := by
  unfold equatorWeight
  nlinarith [sq_nonneg (σ - 1 / 2)]

theorem equatorWeight_eq_iff (σ γ : ℝ) :
    equatorWeight σ γ = equatorWeight (1 / 2) γ ↔
      σ = 1 / 2 := by
  unfold equatorWeight
  constructor
  · intro h
    nlinarith [sq_nonneg (σ - 1 / 2),
      sq_pos_of_ne_zero (sub_ne_zero.2 (show σ ≠ 1 / 2 from by
        intro hs; apply_fun (fun x => x) at hs; exact hs))]
  · intro h; rw [h]

end GppEquatorWeight

#print axioms GppEquatorWeight.equatorWeight_le
