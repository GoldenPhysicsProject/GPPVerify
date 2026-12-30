/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.ArchTermGrowth
import Mathlib.Tactic

/-!
# Deriving logarithmic growth from shifted bound

Logarithmic growth at shifted window implies logarithmic growth
at the window itself (`archLogGrowth_of_shifted`), since the
logarithm is monotone.  Heuristic reading: archimedean diagonal
estimates naturally arrive at shifted scale, from the weight
integral over frequencies above a cutoff; transferring them to
the unshifted window is exact, and deriving the shifted estimate
from the archimedean term is the named obligation.  Heuristic
reading: shifted control fails prime-lag matching earlier, at
the prime step.
-/

noncomputable section

namespace GppDeriveGrowth

open GppArchTermGrowth

/-- Shifted log bound implies log growth, nonnegative coefficient. -/
theorem archLogGrowth_of_shifted
    (arch : ℕ → ℝ) {c bound : ℝ} (hc : 0 ≤ c)
    (h : ∀ N : ℕ, c * Real.log ((N : ℝ) + 2) - bound ≤ arch N) :
    ArchLogGrowth arch c bound := by
  intro N
  have hN := h N
  have hlog : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    by_cases hN0 : (N : ℝ) = 0
    · rw [hN0]
      simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 0 + 2)]
    · exact Real.log_le_log (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hc
  linarith

/-- Pointwise log bound is growth form. -/
theorem archLogGrowth_of_pointwise
    (arch : ℕ → ℝ) {c bound : ℝ}
    (h : ∀ N : ℕ, c * Real.log (N : ℝ) - bound ≤ arch N) :
    ArchLogGrowth arch c bound :=
  h

end GppDeriveGrowth

end

#print axioms GppDeriveGrowth.archLogGrowth_of_shifted
#print axioms GppDeriveGrowth.archLogGrowth_of_pointwise
