/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeReturnConjectureFinite
import Mathlib.Tactic

/-!
# Counterterm return conjecture, finite layer

Touchstone stronger form, tried straight in Lean per
Daniel 2026-12-24: infinite product with pole counterterm,
and vacuum invariance at prime 2. Finite form: counterterm
C shifts the locus by C / (2L); C = 0 is the equator,
C = 2 theta L is the F-theta shift. Prime 2 alone, L = log 2,
already forces the equator in this model. `s = Δ` regardless.
-/

noncomputable section

namespace GppCountertermReturnConjectureFinite

/-- Return ratio with pole counterterm datum. -/
def returnRatioCounter (L C σ : ℝ) : ℝ :=
  Real.exp ((1 - 2 * σ) * L + C)

theorem returnRatioCounter_eq_one_iff {L C σ : ℝ} (hL : L ≠ 0) :
    returnRatioCounter L C σ = 1 ↔ σ = 1 / 2 + C / (2 * L) := by
  unfold returnRatioCounter
  rw [Real.exp_eq_one_iff]
  constructor
  · intro h
    field_simp
    linarith [h]
  · intro h
    rw [h]
    field_simp
    ring

theorem primeTwo_forces_equator {σ : ℝ} :
    returnRatioCounter (Real.log 2) 0 σ = 1 ↔ σ = 1 / 2 := by
  have hL : Real.log 2 ≠ 0 := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ne_of_gt h
  rw [returnRatioCounter_eq_one_iff hL]
  simp

/-- Prime-2 vacuum amplitude datum. -/
def alphaTwo (τ : ℝ) : ℝ :=
  Real.exp (τ * Real.log 2)

theorem alphaTwo_eq_one_iff {τ : ℝ} :
    alphaTwo τ = 1 ↔ τ = 0 := by
  unfold alphaTwo
  rw [Real.exp_eq_one_iff]
  constructor
  · intro h
    have hL : Real.log 2 ≠ 0 := by
      have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact ne_of_gt hp
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hL
  · intro h
    simp [h]

end GppCountertermReturnConjectureFinite

end

#print axioms GppCountertermReturnConjectureFinite.returnRatioCounter_eq_one_iff
