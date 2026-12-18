/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Prime return norm, finite layer

A prime dilation mode of dimension `s` returns with factor
`p^{-s}` against half-density weight `p^{-1/2}`. Modulus ratio
`p^{1/2-σ}`: strict contraction for `σ > 1/2`, strict expansion
for `σ < 1/2`, norm-preserving exactly on the line. Eigenvalue
one for a return mode forces `σ = 1/2` at this finite layer.
`s = Δ` is the identification; this is the prime mechanism layer.
-/

namespace GppPrimeReturn

noncomputable def returnRatio (p σ : ℝ) : ℝ :=
  Real.exp ((1 / 2 - σ) * Real.log p)

theorem returnRatio_pos (p σ : ℝ) : 0 < returnRatio p σ :=
  Real.exp_pos _

theorem returnRatio_lt_one {p σ : ℝ} (hp : 1 < p)
    (hσ : 1 / 2 < σ) : returnRatio p σ < 1 := by
  unfold returnRatio
  rw [Real.exp_lt_one_iff]
  have hlog : 0 < Real.log p := Real.log_pos hp
  nlinarith

theorem returnRatio_gt_one {p σ : ℝ} (hp : 1 < p)
    (hσ : σ < 1 / 2) : 1 < returnRatio p σ := by
  unfold returnRatio
  rw [Real.one_lt_exp_iff]
  have hlog : 0 < Real.log p := Real.log_pos hp
  nlinarith

theorem returnRatio_eq_one_iff {p σ : ℝ} (hp : 1 < p) :
    returnRatio p σ = 1 ↔ σ = 1 / 2 := by
  unfold returnRatio
  rw [Real.exp_eq_one_iff]
  have hlog : Real.log p ≠ 0 :=
    ne_of_gt (Real.log_pos hp)
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_right hlog
    linarith
  · intro h
    rw [h]
    simp

theorem eigenvalue_one_forces_line {p σ : ℝ} (hp : 1 < p)
    {z : ℂ} (hz : z ≠ 0)
    (h : returnRatio p σ * ‖z‖ = ‖z‖) : σ = 1 / 2 := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hratio : returnRatio p σ = 1 := by
    have h2 : returnRatio p σ * ‖z‖ = 1 * ‖z‖ := by
      rw [one_mul]; exact h
    exact mul_right_cancel₀ hnorm h2
  exact (returnRatio_eq_one_iff hp).1 hratio

end GppPrimeReturn

#print axioms GppPrimeReturn.returnRatio_lt_one
#print axioms GppPrimeReturn.returnRatio_eq_one_iff
#print axioms GppPrimeReturn.eigenvalue_one_forces_line
