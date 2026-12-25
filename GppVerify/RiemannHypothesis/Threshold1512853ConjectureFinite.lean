/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound1105733ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 1512853 conjecture, finite layer

Touchstone bolder, BamBam c=67/100, Daniel
2026-12-24: N=1512853 holds margin 0.00652,
N=1512852 killed margin 0.00344 numeric.
Conditional bounds named. Failure log root fix
verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold1512853ConjectureFinite

theorem threshold_1512853_of_bounds
    (hlog : Real.log 1512853 < 14.229508)
    (hlog1 : Real.log 1512854 < 14.229509)
    (hsqrt : Real.sqrt 1512853 < 1229.980895) :
    Real.log (1512853 + 1) + 2 * Real.sqrt 1512853 * Real.log 1512853
      ≤ (Real.log 2 - 67 / 100) * 1512853 := by
  have hterm : 2 * Real.sqrt 1512853 * Real.log 1512853
      ≤ 2 * 1229.980895 * 14.229508 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold1512853ConjectureFinite

end

#print axioms GppThreshold1512853ConjectureFinite.threshold_1512853_of_bounds
