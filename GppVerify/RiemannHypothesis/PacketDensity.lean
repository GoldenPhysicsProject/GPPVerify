/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DensityBound
import Mathlib.Tactic

/-!
# Packet density average form

Pointwise density lower bound is too strong for packets, whose
density can vanish at points; average form is exact scope.
Weight at least reciprocal on shell and density nonnegative
give weighted integral at least shell-end reciprocal times
density integral (`packet_density_average_lower`).  Heuristic
reading: packet density integral over shell is shell mass, and
verifying shell mass lower bound for actual packets, uniformly
in shell, is named obligation; pointwise bound would be false
reading.  Heuristic reading: shifted control fails prime-lag
matching earlier, at prime step.
-/

noncomputable section

namespace GppPacketDensity

open MeasureTheory intervalIntegral

/-- Average density form of shell lower bound. -/
theorem packet_density_average_lower
    (w d : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, 1 / t ≤ w t)
    (hd : ∀ t ∈ Set.Icc a b, 0 ≤ d t)
    (hdi : IntervalIntegrable d MeasureTheory.volume a b)
    (hwd : IntervalIntegrable (fun t => w t * d t)
      MeasureTheory.volume a b) :
    (1 / b) * (∫ t in a..b, d t) ≤ ∫ t in a..b, w t * d t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpoint : ∀ t ∈ Set.Icc a b, (1 / b) * d t ≤ w t * d t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hrec : 1 / b ≤ 1 / t :=
      one_div_le_one_div_of_le htpos ht.2
    exact mul_le_mul_of_nonneg_right (le_trans hrec (hw t ht)) (hd t ht)
  have hci : IntervalIntegrable (fun t => (1 / b) * d t)
      MeasureTheory.volume a b :=
    hdi.const_mul (1 / b)
  have hcomp : (∫ t in a..b, (1 / b) * d t) ≤
      ∫ t in a..b, w t * d t :=
    intervalIntegral.integral_mono_on hab hci hwd
      (fun t ht => hpoint t (Set.uIcc_of_le hab ▸ ht))
  rw [intervalIntegral.integral_const_mul] at hcomp
  exact hcomp

end GppPacketDensity

end

#print axioms GppPacketDensity.packet_density_average_lower
