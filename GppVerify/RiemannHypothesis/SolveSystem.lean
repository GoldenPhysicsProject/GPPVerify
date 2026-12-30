/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.CoefficientSystem
import Mathlib.Tactic

/-!
# Solving the coefficient system: fixed point of the tail operator

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. The coefficient system says each coefficient is its prime
target minus its common-multiple tail. That is a fixed-point equation
for the tail operator `tailOperator τ`:

`tailOperator τ a q = τ q - ∑' k, a (k+2) * a (q*(k+2))` for `q > 1`,
and `1` at `q = 1`.

`coefficientSystem_of_fixedPoint`: a fixed point of the tail operator,
together with ratio cancellation, solves the coefficient system.
`fixedPoint_of_coefficientSystem`: every solution is a fixed point.
Solving the system is therefore exactly finding a fixed point with
cancellation. A contraction estimate for the tail operator in a
weighted coefficient norm would give existence and uniqueness by
Banach; whether the prime targets admit such a norm, with Lipschitz
constant below one, is the named falsifier. It is not asserted. The
shifted control fails prime-lag matching before this joint.
-/

noncomputable section

namespace GppSolveSystem

open GppRatioCancellation GppCoefficientSystem

/-- Tail operator: target minus common-multiple tail, normalized. -/
def tailOperator (τ a : ℕ → ℝ) (q : ℕ) : ℝ :=
  if q = 0 then a 0
  else if q = 1 then 1
  else τ q - ∑' k : ℕ, a (k + 2) * a (q * (k + 2))

/-- Fixed point plus cancellation solves the coefficient system. -/
theorem coefficientSystem_of_fixedPoint {a τ : ℕ → ℝ}
    (hfix : tailOperator τ a = a)
    (hcancel : RatioCancellation a) :
    CoefficientSystem a τ := by
  refine ⟨hcancel, ?_, ?_⟩
  · intro q hq
    have hsplit := ratioCoeff_one_split (hcancel.1 1 q)
    have ha1 : a 1 = 1 := by
      have h := congrFun hfix 1
      simp [tailOperator] at h
      exact h.symm
    have haq : a q = τ q - ∑' k : ℕ, a (k + 2) * a (q * (k + 2)) := by
      have h := congrFun hfix q
      simp [tailOperator, show q ≠ 0 by omega, show q ≠ 1 by omega] at h
      exact h.symm
    rw [ha1, one_mul, haq] at hsplit
    linarith
  · have h := congrFun hfix 1
    simp [tailOperator] at h
    exact h.symm

/-- Every solution of the coefficient system is a fixed point. -/
theorem fixedPoint_of_coefficientSystem {a τ : ℕ → ℝ}
    (h : CoefficientSystem a τ) {q : ℕ} :
    tailOperator τ a q = a q := by
  by_cases h0 : q = 0
  · simp [tailOperator, h0]
  · by_cases h1 : q = 1
    · simp [tailOperator, h0, h1, h.2.2]
    · have hq1 : 1 < q := by omega
      simp [tailOperator, h0, h1, coefficient_eq_target_sub_tail h hq1]

end GppSolveSystem

end

#print axioms GppSolveSystem.coefficientSystem_of_fixedPoint
#print axioms GppSolveSystem.fixedPoint_of_coefficientSystem
