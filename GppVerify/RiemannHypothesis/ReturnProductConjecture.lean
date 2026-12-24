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
    have h2 : (σ - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.1 h2
    linarith
  · intro h; rw [h]

end GppEquatorWeight

#print axioms GppEquatorWeight.equatorWeight_le


namespace GppAlphaConjecture

theorem alpha_product_forces_tau {τ : ℝ}
    (h : Real.exp (τ * Real.log 2) *
      Real.exp (τ * Real.log 3) = 1) : τ = 0 := by
  rw [← Real.exp_add, Real.exp_eq_one_iff] at h
  have hlog : 0 < Real.log 2 + Real.log 3 := by
    positivity
  have : τ * (Real.log 2 + Real.log 3) = 0 := by
    linarith [h]
  rcases mul_eq_zero.1 this with hτ | hsum
  · exact hτ
  · linarith

theorem alpha_product_counterexample :
    ¬ ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 →
      a = 1 ∧ b = 1 := by
  intro h
  have := h 2 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this

end GppAlphaConjecture

#print axioms GppAlphaConjecture.alpha_product_forces_tau
#print axioms GppAlphaConjecture.alpha_product_counterexample

namespace GppCountertermBound

theorem sigma_deviation_bound {L C K σ : ℝ}
    (hL : 0 < L) (hC : |C| ≤ K)
    (h : Real.exp ((1 - 2 * σ) * L + C) = 1) :
    |σ - 1 / 2| ≤ K / (2 * L) := by
  rw [Real.exp_eq_one_iff] at h
  have hσ : σ - 1 / 2 = C / (2 * L) := by
    field_simp
    linarith
  rw [hσ, abs_div]
  have h2L : |(2 : ℝ) * L| = 2 * L := by
    rw [abs_of_pos (by positivity)]
  rw [h2L]
  apply div_le_div_of_nonneg_right hC (by positivity)

theorem counterterm_not_forced :
    ¬ ∀ C L : ℝ, 0 < L → C / L = 0 := by
  intro h
  have := h 1 1 one_pos
  norm_num at this

end GppCountertermBound

#print axioms GppCountertermBound.sigma_deviation_bound
#print axioms GppCountertermBound.counterterm_not_forced
