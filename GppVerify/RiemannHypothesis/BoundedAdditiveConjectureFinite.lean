/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeCoeffSevenConjectureFinite
import Mathlib.Tactic

/-!
# Bounded additive conjecture, finite layer

Touchstone turn, BamBam reply, Daniel 2026-12-24:
bounded on finite set does not force linear, C = x^2
counterexample; physical boundedness interval/whole
line. Finite rational version: additive C is exactly
linear on rationals, C q = q C 1, no boundedness needed.
Boundedness is what extends rational linearity to reals.
Failure log: finite-set boundedness is vacuous, every
function is bounded on a finite set. `s = Δ` regardless.
-/

noncomputable section

namespace GppBoundedAdditiveConjectureFinite

theorem additive_rat_linear {C : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, C (x + y) = C x + C y) (q : ℚ) :
    C q = q * C 1 := by
  have h0 : C 0 = 0 := by
    have h := hadd 0 0
    simp at h
    linarith [h]
  let φ : ℝ →+ ℝ := { toFun := C, map_zero' := h0, map_add' := hadd }
  have h := map_rat_smul φ q (1 : ℝ)
  simp [φ] at h
  rw [h]
  simp [Rat.smul_def]
  ring

theorem finite_set_bounded_vacuous :
    ∃ C : ℝ → ℝ, (∀ x ∈ ({0, 1} : Finset ℝ), |C x| ≤ 1) ∧
      C (1 / 2) ≠ (1 / 2) * C 1 := by
  refine ⟨fun x => x ^ 2, ?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num
  · norm_num

end GppBoundedAdditiveConjectureFinite

end

#print axioms GppBoundedAdditiveConjectureFinite.additive_rat_linear
