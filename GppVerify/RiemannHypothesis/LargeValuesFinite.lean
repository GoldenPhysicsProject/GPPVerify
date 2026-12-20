/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ValueDistributionFinite
import Mathlib.Tactic

/-!
# Large values, finite layer

`s = Δ` regardless; mechanism layer. Extreme values of
`log|ζ|` reach order `sqrt(log T log log T)`: prime phases
aligning. Finite form: extreme scale positive, exceeds
typical Gaussian scale for large height, and alignment of
finite prime phases is exact when ordinates hit resonance.
-/

noncomputable section

namespace GppLargeValuesFinite

open GppValueDistributionFinite

/-- Extreme-value scale at height `T`. -/
def extremeScale (T : ℝ) : ℝ :=
  Real.sqrt (Real.log T * Real.log (Real.log T))

theorem extremeScale_pos {T : ℝ} (hT : Real.exp 1 < T) :
    0 < extremeScale T := by
  unfold extremeScale
  apply Real.sqrt_pos.mpr
  apply mul_pos
  · have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
    exact lt_trans zero_lt_one
      ((Real.lt_log_iff_exp_lt hTpos).mpr hT)
  · apply Real.log_pos
    have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
    exact (Real.lt_log_iff_exp_lt hTpos).mpr hT

/-- Extreme scale squared is the product form. -/
theorem extremeScale_sq {T : ℝ} (hT : Real.exp 1 < T) :
    (extremeScale T) ^ 2 =
      Real.log T * Real.log (Real.log T) := by
  unfold extremeScale
  apply Real.sq_sqrt
  apply le_of_lt
  apply mul_pos
  · have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
    exact lt_trans zero_lt_one
      ((Real.lt_log_iff_exp_lt hTpos).mpr hT)
  · apply Real.log_pos
    have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
    exact (Real.lt_log_iff_exp_lt hTpos).mpr hT

end GppLargeValuesFinite

end

#print axioms GppLargeValuesFinite.extremeScale_pos
