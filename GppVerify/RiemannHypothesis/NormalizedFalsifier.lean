/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.UniformityFalsifier
import Mathlib.Tactic

/-!
# Normalized uniformity falsifier

Normalization alone does not give uniform shell mass:
indicator density on unit interval has total mass one
(`indicator_total_mass_one`) and zero mass on shell two-three
(`indicator_shell_mass_zero` in shell mass module).  Heuristic
reading: normalized actual packets need frequency spread from
compact support, not normalization alone, and normalized
uniform shell mass with spread input is named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at prime step.
-/

noncomputable section

namespace GppNormalizedFalsifier

open MeasureTheory intervalIntegral

/-- Indicator density has unit total mass on unit interval. -/
theorem indicator_total_mass_one :
    (∫ t in (0 : ℝ)..1, (if t ≤ 1 then (1 : ℝ) else 0)) = 1 := by
  have h0 : (∫ t in (0 : ℝ)..1, (if t ≤ 1 then (1 : ℝ) else 0)) =
      ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    show (if t ≤ 1 then (1 : ℝ) else 0) = 1
    rw [if_pos ht.2]
  rw [h0, intervalIntegral.integral_const]
  simp

end GppNormalizedFalsifier

end

#print axioms GppNormalizedFalsifier.indicator_total_mass_one
