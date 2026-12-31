/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.SpreadInput
import Mathlib.Tactic

/-!
# Actual Lipschitz form

Derivative bound gives Lipschitz density
(`lipschitz_of_deriv_bound`), by mean value theorem on each
pair.  Heuristic reading: actual packet density derivative is
controlled by compact-support moments, so derivative bound is
verifiable form of spread input; computing that bound for
actual packet density is named obligation.  Heuristic reading:
shifted control fails prime-lag matching earlier, at prime
step.
-/

noncomputable section

namespace GppActualLipschitz

/-- Derivative bound gives Lipschitz estimate. -/
theorem lipschitz_of_deriv_bound
    (d : ℝ → ℝ) {K : ℝ} (_hK : 0 ≤ K)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ d t)
    (hderiv : ∀ t : ℝ, |deriv d t| ≤ K) :
    ∀ x y : ℝ, |d x - d y| ≤ K * |x - y| := by
  intro x y
  rcases le_total y x with h | h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · simp [_hK]
    · obtain ⟨c, hc, hceq⟩ :=
        exists_deriv_eq_slope d hlt
          (fun t _ => (hdiff t).continuousAt.continuousWithinAt)
          (fun t _ => (hdiff t).differentiableWithinAt)
      have hderivc := hderiv c
      have hxy : 0 < x - y := by linarith
      have hslope : d x - d y = deriv d c * (x - y) := by
        rw [hceq]
        field_simp
      rw [hslope, abs_mul, abs_of_pos hxy]
      exact mul_le_mul_of_nonneg_right hderivc (le_of_lt hxy)
  · rcases eq_or_lt_of_le h with rfl | hlt
    · simp [_hK]
    · obtain ⟨c, hc, hceq⟩ :=
        exists_deriv_eq_slope d hlt
          (fun t _ => (hdiff t).continuousAt.continuousWithinAt)
          (fun t _ => (hdiff t).differentiableWithinAt)
      have hderivc := hderiv c
      have hyx : 0 < y - x := by linarith
      have hslope : d y - d x = deriv d c * (y - x) := by
        rw [hceq]
        field_simp
      have habs : |d x - d y| = |d y - d x| := abs_sub_comm _ _
      rw [habs, hslope, abs_mul, abs_of_pos hyx]
      have hxy : |x - y| = y - x := by
        rw [abs_of_neg (by linarith)]; ring
      rw [hxy]
      exact mul_le_mul_of_nonneg_right hderivc (le_of_lt hyx)

end GppActualLipschitz

end

#print axioms GppActualLipschitz.lipschitz_of_deriv_bound
