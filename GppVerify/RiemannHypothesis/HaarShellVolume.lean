/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Haar shell volume

Literal scope: interval integrals of `x⁻¹` (Haar `dx/x` on
`ℝ>0`). For `p > 1` both shells `[1/p, 1]` and `[1, p]` have
volume `log p`. With `dx` instead the volumes are `1 - 1/p` and
`p - 1`, unequal for `p > 1`.
-/

open intervalIntegral Real

namespace GppHaarShell

variable {p : ℝ}

/-- Outer shell volume. -/
theorem outer_shell (hp : 1 < p) : ∫ x in (1:ℝ)..p, x⁻¹ = log p := by
  rw [integral_inv_of_pos one_pos (by linarith)]
  simp

/-- Inner shell volume. -/
theorem inner_shell (hp : 1 < p) : ∫ x in (1/p)..(1:ℝ), x⁻¹ = log p := by
  have hp0 : (0:ℝ) < p := by linarith
  rw [integral_inv_of_pos (by positivity) one_pos]
  simp [one_div]

/-- The two shells have equal Haar volume. -/
theorem shells_equal (hp : 1 < p) :
    (∫ x in (1/p)..(1:ℝ), x⁻¹) = ∫ x in (1:ℝ)..p, x⁻¹ := by
  rw [inner_shell hp, outer_shell hp]

/-- Falsifier: with `dx` the shell volumes differ for `p > 1`. -/
theorem dx_shells_unequal (hp : 1 < p) :
    (∫ x in (1/p)..(1:ℝ), (1:ℝ)) ≠ ∫ x in (1:ℝ)..p, (1:ℝ) := by
  simp only [integral_const, smul_eq_mul, mul_one]
  have hp0 : (0:ℝ) < p := by linarith
  intro h
  have h1 : (1:ℝ) - 1/p < p - 1 := by
    have h2 : (0:ℝ) < 1/p := by positivity
    have h3 : (1:ℝ)/p < 1 := by
      rw [div_lt_one hp0]; exact hp
    nlinarith [h2, h3, hp, mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp)]
  exact ne_of_lt h1 h

end GppHaarShell

#print axioms GppHaarShell.outer_shell
#print axioms GppHaarShell.inner_shell
#print axioms GppHaarShell.shells_equal
#print axioms GppHaarShell.dx_shells_unequal
