/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ShiftedEstimate
import Mathlib.Tactic

/-!
# Increment bound from shell weight

Shell weight at least `c / t` gives logarithmic increment at
least `c` times logarithmic shell ratio
(`shell_integral_lower`), by integral comparison against
reciprocal.  Heuristic reading: archimedean diagonal increment
over a frequency shell is shell integral of archimedean weight,
and weight lower bound on shell is what must be verified from
archimedean term; that verification is named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppIncrementBound

open MeasureTheory intervalIntegral

/-- Shell weight lower bound gives log increment lower bound. -/
theorem shell_integral_lower
    (w : ℝ → ℝ) {c : ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, c / t ≤ w t)
    (hwi : IntervalIntegrable w MeasureTheory.volume a b) :
    c * (Real.log b - Real.log a) ≤ ∫ t in a..b, w t := by
  have hcomp : (∫ t in a..b, c / t) ≤ ∫ t in a..b, w t := by
    apply intervalIntegral.integral_mono_on hab _ hwi
    · have hci : IntervalIntegrable (fun t => c / t) MeasureTheory.volume a b :=
        (continuousOn_const.div continuousOn_id
          (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) hab
      exact hci
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact hw t ht
  have hint : (∫ t in a..b, c / t) = c * (Real.log b - Real.log a) := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    have h := integral_inv_of_pos ha (lt_of_lt_of_le ha hab)
    rw [show (∫ t in a..b, t⁻¹) = Real.log (b / a) from h]
    rw [Real.log_div (ne_of_gt (lt_of_lt_of_le ha hab)) (ne_of_gt ha)]
  rw [hint] at hcomp
  exact hcomp

end GppIncrementBound

end

#print axioms GppIncrementBound.shell_integral_lower
