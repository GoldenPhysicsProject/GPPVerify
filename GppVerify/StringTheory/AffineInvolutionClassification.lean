/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Affine involutions on log-scale (Why String Theory Works v5, T6)

Classification replacing "unique involutive automorphism": affine
involutions of log-scale are the identity and `x ↦ -x + b`;
equivalently `t ↦ c / t` for `c > 0` on `(0, ∞)`. T-duality
(`c = α'`) and shadow (`c = 1`) are two members distinguished by
their constants; identifying the dualities is a named
correspondence, not part of this theorem.

Cheapest falsifier: continuity alone does not classify. A
piecewise-linear decreasing involution that is not affine exists,
so the affine (or automorphism) hypothesis is load-bearing.
-/

namespace GppAffineInvolution

/-- Affine involution classification: `x ↦ a x + b` involutive
exactly when `a = 1, b = 0` or `a = -1`. -/
theorem affine_involutive_iff (a b : ℝ) :
    (∀ x : ℝ, a * (a * x + b) + b = x) ↔
      (a = 1 ∧ b = 0) ∨ a = -1 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    have ha : a ^ 2 = 1 := by linarith
    have : a = 1 ∨ a = -1 := sq_eq_one_iff.mp ha
    rcases this with rfl | rfl
    · left
      constructor <;> linarith
    · right
      rfl
  · rintro (⟨rfl, rfl⟩ | rfl) <;> intro x <;> ring

/-- Log-scale involution `t ↦ c / t` on positive reals. -/
noncomputable def dual (c t : ℝ) : ℝ := c / t

theorem dual_involutive {c t : ℝ} (hc : c ≠ 0) (_ht : t ≠ 0) :
    dual c (dual c t) = t := by
  simp [dual, hc, ht]

/-- Fixed point of `t ↦ c / t` at `t = √c` for `c > 0`. -/
theorem dual_fixed_sqrt {c : ℝ} (hc : 0 < c) :
    dual c (Real.sqrt c) = Real.sqrt c := by
  rw [dual, div_eq_iff (Real.sqrt_pos.mpr hc).ne']
  exact (Real.mul_self_sqrt hc.le).symm

/-- Two members distinguished by constants: shadow `c = 1` and
T-duality `c = α'` differ as maps when `α' ≠ 1`. -/
theorem dual_ne_of_const_ne {c d : ℝ} (h : c ≠ d) :
    dual c ≠ dual d := by
  intro heq
  have := congrFun heq 1
  simp [dual] at this
  exact h this

/-- **Falsifier:** a continuous involution of log-scale that is
not affine. Continuity alone does not classify; the affine or
automorphism hypothesis does the work. -/
noncomputable def piecewiseInvolution (x : ℝ) : ℝ :=
  if 0 ≤ x then -x / 2 else -2 * x

theorem piecewiseInvolution_involutive (x : ℝ) :
    piecewiseInvolution (piecewiseInvolution x) = x := by
  by_cases hx : 0 ≤ x
  · have h1 : piecewiseInvolution x = -x / 2 := if_pos hx
    rw [h1]
    by_cases hx0 : x = 0
    · simp [piecewiseInvolution, hx0]
    · have h2 : ¬ (0 : ℝ) ≤ -x / 2 := by
        have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        linarith
      rw [piecewiseInvolution, if_neg h2]
      ring
  · have h1 : piecewiseInvolution x = -2 * x := if_neg hx
    rw [h1]
    have h2 : (0 : ℝ) ≤ -2 * x := by linarith [lt_of_not_ge hx]
    rw [piecewiseInvolution, if_pos h2]
    ring

theorem piecewiseInvolution_not_affine :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, piecewiseInvolution x = a * x + b := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have e0 : piecewiseInvolution 0 = 0 := by simp [piecewiseInvolution]
  have e1 : piecewiseInvolution 1 = -1 / 2 := by simp [piecewiseInvolution]
  have em1 : piecewiseInvolution (-1) = 2 := by
    rw [piecewiseInvolution, if_neg (by norm_num)]
    norm_num
  rw [e0] at h0
  rw [e1] at h1
  rw [em1] at hm1
  linarith

end GppAffineInvolution

#print axioms GppAffineInvolution.affine_involutive_iff
#print axioms GppAffineInvolution.dual_involutive
#print axioms GppAffineInvolution.dual_fixed_sqrt
#print axioms GppAffineInvolution.dual_ne_of_const_ne
#print axioms GppAffineInvolution.piecewiseInvolution_involutive
#print axioms GppAffineInvolution.piecewiseInvolution_not_affine
