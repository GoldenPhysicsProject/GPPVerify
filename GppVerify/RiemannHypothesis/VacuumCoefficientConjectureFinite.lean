/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CountertermBoundConjectureFinite
import Mathlib.Tactic

/-!
# Vacuum coefficient conjecture, finite layer

Touchstone conjecture, BamBam turn, Daniel 2026-12-24:
vacuum invariance at prime 2 forces a = 2 log 2 / sqrt 2
in window log 2 < L < log 3. Stronger form tried here:
one coefficient a forced simultaneously at primes 2 and 3
with same normalization, a = 2 log p / sqrt 2 for p = 2, 3.
That stronger form is killed: it would give log 2 = log 3.
Coefficients must be prime-indexed, not one universal a.
`s = Δ` regardless; mechanism layer, finite form.
-/

noncomputable section

namespace GppVacuumCoefficientConjectureFinite

/-- Vacuum coefficient at prime p, sqrt-2 normalization. -/
def vacuumCoeff (p : ℝ) : ℝ :=
  2 * Real.log p / Real.sqrt 2

theorem vacuumCoeff_two_pos :
    0 < vacuumCoeff 2 := by
  unfold vacuumCoeff
  positivity

theorem not_simultaneous_two_three (a : ℝ) :
    ¬ (a = vacuumCoeff 2 ∧ a = vacuumCoeff 3) := by
  intro h
  have heq : vacuumCoeff 2 = vacuumCoeff 3 := by
    rw [← h.1, h.2]
  unfold vacuumCoeff at heq
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hlog : Real.log 2 = Real.log 3 := by
    field_simp at heq
    linarith [heq]
  have hexp : Real.exp (Real.log 2) = Real.exp (Real.log 3) := by
    rw [hlog]
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_log (by norm_num : (0:ℝ) < 3)] at hexp
  norm_num at hexp

end GppVacuumCoefficientConjectureFinite

end

#print axioms GppVacuumCoefficientConjectureFinite.not_simultaneous_two_three
