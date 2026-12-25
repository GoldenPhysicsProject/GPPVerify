/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound1512853ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 5588116 conjecture, finite layer

Touchstone bolder, BamBam c=17/25, Daniel
2026-12-24: N=5588116 holds margin 0.00104,
N=5588115 killed margin 0.00469 numeric.
Conditional bounds named. Failure log root fix
verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold5588116ConjectureFinite

theorem threshold_5588116_of_bounds
    (hlog : Real.log 5588116 < 15.53615276)
    (hlog1 : Real.log 5588117 < 15.53615294)
    (hlog2 : (0.69314718055 : ℝ) < Real.log 2)
    (hsqrt : Real.sqrt 5588116 < 2363.91962639) :
    Real.log (5588116 + 1) + 2 * Real.sqrt 5588116 * Real.log 5588116
      ≤ (Real.log 2 - 17 / 25) * 5588116 := by
  have hterm : 2 * Real.sqrt 5588116 * Real.log 5588116
      ≤ 2 * 2363.91962639 * 15.53615276 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, hlog2]

end GppThreshold5588116ConjectureFinite

end

#print axioms GppThreshold5588116ConjectureFinite.threshold_5588116_of_bounds
