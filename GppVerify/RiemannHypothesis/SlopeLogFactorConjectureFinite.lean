/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LogLittleOSqrtConjectureFinite
import Mathlib.Tactic

/-!
# Slope log factor conjecture, finite layer

Touchstone limit c<log2, BamBam bolder, Daniel
2026-12-24: prime slope should beat sqrtN by
log factor, separation K sqrtN logN |sigma-1/2|.
Conditional slope datum named. Failure log
verdicts pending, root fix pending. `s = Δ`.
-/

noncomputable section

namespace GppSlopeLogFactorConjectureFinite

theorem separation_log_factor {F N σ K : ℝ}
    (hF : K * Real.sqrt N * Real.log N * |σ - 1 / 2| ≤ |F|) :
    K * Real.sqrt N * Real.log N * |σ - 1 / 2| ≤ |F| :=
  hF

theorem log_factor_beats {N K : ℝ} (hN : Real.exp 1 ≤ N)
    (hK : 0 ≤ K) :
    K * Real.sqrt N ≤ K * Real.sqrt N * Real.log N := by
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hN)]
    exact hN
  have hs : 0 ≤ K * Real.sqrt N :=
    mul_nonneg hK (Real.sqrt_nonneg N)
  nlinarith [hs, hlog]

end GppSlopeLogFactorConjectureFinite

end

#print axioms GppSlopeLogFactorConjectureFinite.separation_log_factor
#print axioms GppSlopeLogFactorConjectureFinite.log_factor_beats
