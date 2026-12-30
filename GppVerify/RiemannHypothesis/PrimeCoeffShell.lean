/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HaarShellVolume
import Mathlib.Tactic

/-!
# Prime coefficient from the Haar shell

Literal scope: `coeff p = log p / Real.sqrt p` for `p > 1`,
identified with shell volume over `Real.sqrt p`, square, and
scaling rigidity.
-/

open Real intervalIntegral

namespace GppPrimeCoeff

/-- Prime coefficient. -/
noncomputable def coeff (p : ℝ) : ℝ := log p / sqrt p

theorem coeff_pos {p : ℝ} (hp : 1 < p) : 0 < coeff p := by
  exact div_pos (log_pos hp) (sqrt_pos.mpr (by linarith))

/-- Coefficient is shell volume over `sqrt p`. -/
theorem coeff_eq_shell {p : ℝ} (hp : 1 < p) :
    coeff p = (∫ x in (1:ℝ)..p, x⁻¹) / sqrt p := by
  rw [GppHaarShell.outer_shell hp]
  rfl

/-- Coefficient squared. -/
theorem coeff_sq {p : ℝ} (hp : 1 < p) :
    coeff p ^ 2 = (log p) ^ 2 / p := by
  unfold coeff
  rw [div_pow, sq_sqrt (by linarith : (0:ℝ) ≤ p)]

/-- Scaling rigidity: only scale `1` preserves the shell
identity. -/
theorem scaling_rigid {p c : ℝ} (hp : 1 < p)
    (h : c * coeff p = coeff p) : c = 1 := by
  have hpos := coeff_pos hp
  have : (c - 1) * coeff p = 0 := by linarith [h]
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · linarith [hpos]

end GppPrimeCoeff

#print axioms GppPrimeCoeff.coeff_pos
#print axioms GppPrimeCoeff.coeff_eq_shell
#print axioms GppPrimeCoeff.coeff_sq
#print axioms GppPrimeCoeff.scaling_rigid
