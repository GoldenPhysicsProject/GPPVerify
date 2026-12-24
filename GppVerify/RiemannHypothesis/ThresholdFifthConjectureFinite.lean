/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ConcreteSeparationConjectureFinite
import Mathlib.Tactic

/-!
# Threshold fifth conjecture, finite layer

Touchstone sharpen, BamBam c=1/5, Daniel 2026-12-24:
crossing numeric N=747, N=1000 condition holds
log 1001 + 2 sqrt 1000 log 1000 <= (log 2 - 1/5) 1000
margin 455 <= 493. Failure log: PrimeReturn root red
pending log approval, stack not banked beyond
FixedLocus. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppThresholdFifthConjectureFinite

open GppThresholdThousandConjectureFinite

theorem threshold_thousand_fifth :
    Real.log (1000 + 1) + 2 * Real.sqrt 1000 * Real.log 1000
      ≤ (Real.log 2 - 1 / 5) * 1000 := by
  have hsqrt : Real.sqrt (1000 : ℝ) ≤ 32 := by
    have h := Real.sqrt_le_sqrt (show (1000 : ℝ) ≤ 1024 by norm_num)
    have h2 : Real.sqrt (1024 : ℝ) = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h2] at h
  have hterm : 2 * Real.sqrt 1000 * Real.log 1000 ≤ 2 * 32 * 7 := by
    apply mul_le_mul _ log_thousand_lt_seven.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [log_thousand_one_lt_seven, hterm, Real.log_two_gt_d9]

end GppThresholdFifthConjectureFinite

end

#print axioms GppThresholdFifthConjectureFinite.threshold_thousand_fifth
