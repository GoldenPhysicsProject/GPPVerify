/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ActualArchWeight
import Mathlib.Tactic

/-!
# Finite shell piece

Weight bounded below on a finite shell has shell integral
bounded below by bound times shell length
(`finite_shell_integral_lower`).  Heuristic reading: negative
near-zero archimedean region is finite shell, so its
contribution is bounded constant absorbed into growth bound,
while eventual reciprocal bound carries logarithmic growth.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppFiniteShellPiece

open MeasureTheory intervalIntegral

/-- Finite shell integral lower bound from pointwise bound. -/
theorem finite_shell_integral_lower
    (w : ℝ → ℝ) {M a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, -M ≤ w t)
    (hwi : IntervalIntegrable w MeasureTheory.volume a b) :
    -M * (b - a) ≤ ∫ t in a..b, w t := by
  have hci : IntervalIntegrable (fun _ => -M) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hcomp : (∫ _t in a..b, -M) ≤ ∫ t in a..b, w t :=
    intervalIntegral.integral_mono_on hab hci hwi
      (fun t ht => hw t (Set.uIcc_of_le hab ▸ ht))
  rw [intervalIntegral.integral_const] at hcomp
  have hsmul : (b - a) • (-M) = -M * (b - a) := by
    rw [smul_eq_mul]; ring
  rw [hsmul] at hcomp
  exact hcomp

end GppFiniteShellPiece

end

#print axioms GppFiniteShellPiece.finite_shell_integral_lower
