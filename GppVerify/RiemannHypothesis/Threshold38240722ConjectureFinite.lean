/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound16668023ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 38240722 conjecture, finite layer

Touchstone bolder, BamBam c=11/16, Daniel
2026-12-24: N=38240722 holds margin 0.00237,
N=38240721 killed margin 0.00013 numeric.
Conditional bounds named. Failure log root fix
verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold38240722ConjectureFinite

theorem threshold_38240722_of_bounds
    (hlog : Real.log 38240722 < 17.45941153)
    (hlog1 : Real.log 38240723 < 17.45941156)
    (hlog2 : (0.69314718055 : ℝ) < Real.log 2)
    (hsqrt : Real.sqrt 38240722 < 6183.90831110) :
    Real.log (38240722 + 1) + 2 * Real.sqrt 38240722 * Real.log 38240722
      ≤ (Real.log 2 - 11 / 16) * 38240722 := by
  have hterm : 2 * Real.sqrt 38240722 * Real.log 38240722
      ≤ 2 * 6183.90831110 * 17.45941153 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, hlog2]

end GppThreshold38240722ConjectureFinite

end

#print axioms GppThreshold38240722ConjectureFinite.threshold_38240722_of_bounds
