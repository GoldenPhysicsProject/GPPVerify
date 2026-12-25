/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound8978ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 19107 conjecture, finite layer

Touchstone bolder c, BamBam c=11/20, Daniel
2026-12-24: N=19107 holds margin 0.00316,
N=19106 killed margin 0.054 numeric. Conditional
log/sqrt bounds named exact. Failure log root fix
verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold19107ConjectureFinite

theorem threshold_19107_of_bounds
    (hlog : Real.log 19107 < 9.857811)
    (hlog1 : Real.log 19108 < 9.857863)
    (hsqrt : Real.sqrt 19107 < 138.228073) :
    Real.log (19107 + 1) + 2 * Real.sqrt 19107 * Real.log 19107
      ≤ (Real.log 2 - 11 / 20) * 19107 := by
  have hterm : 2 * Real.sqrt 19107 * Real.log 19107
      ≤ 2 * 138.228073 * 9.857811 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold19107ConjectureFinite

end

#print axioms GppThreshold19107ConjectureFinite.threshold_19107_of_bounds
