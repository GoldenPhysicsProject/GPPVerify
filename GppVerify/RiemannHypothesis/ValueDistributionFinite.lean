/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.MomentsFinite
import Mathlib.Tactic

/-!
# Value distribution, finite layer

`s = Δ` regardless; mechanism layer. `log|ζ|` on the equator
is approximately Gaussian with variance `(1/2) log log T`:
prime phases add like independent rotations. Finite form:
variance positive for large height, increasing, and standard
deviation is its square root. Central limit structure from
incommensurate prime rotations `log p`.
-/

noncomputable section

namespace GppValueDistributionFinite

/-- Variance of `log|ζ|` at height `T`. -/
def logVariance (T : ℝ) : ℝ :=
  Real.log (Real.log T) / 2

theorem logVariance_pos {T : ℝ} (hT : Real.exp 1 < T) :
    0 < logVariance T := by
  unfold logVariance
  apply div_pos _ (by norm_num)
  apply Real.log_pos
  have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
  exact (Real.lt_log_iff_exp_lt hTpos).mpr hT

theorem logVariance_mono {T₁ T₂ : ℝ}
    (h₁ : 1 < T₁) (h : T₁ ≤ T₂) :
    logVariance T₁ ≤ logVariance T₂ := by
  unfold logVariance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (Real.log_pos h₁)
  exact Real.log_le_log (by linarith) h

/-- Standard deviation. -/
def logStd (T : ℝ) : ℝ :=
  Real.sqrt (logVariance T)

theorem logStd_sq {T : ℝ} (hT : Real.exp 1 < T) :
    (logStd T) ^ 2 = logVariance T :=
  Real.sq_sqrt (le_of_lt (logVariance_pos hT))

end GppValueDistributionFinite

end

#print axioms GppValueDistributionFinite.logVariance_mono
