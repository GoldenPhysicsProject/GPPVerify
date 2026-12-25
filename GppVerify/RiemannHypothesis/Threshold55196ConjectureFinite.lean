/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound19107ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 55196 conjecture, finite layer

Touchstone bolder, BamBam c=3/5, Daniel 2026-12-24:
N=55196 holds margin 0.01719, N=55195 killed
margin 0.02095 numeric. Conditional bounds named.
Failure log root fix verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppThreshold55196ConjectureFinite

theorem threshold_55196_of_bounds
    (hlog : Real.log 55196 < 10.918646)
    (hlog1 : Real.log 55197 < 10.918664)
    (hsqrt : Real.sqrt 55196 < 234.938290) :
    Real.log (55196 + 1) + 2 * Real.sqrt 55196 * Real.log 55196
      ≤ (Real.log 2 - 3 / 5) * 55196 := by
  have hterm : 2 * Real.sqrt 55196 * Real.log 55196
      ≤ 2 * 234.938290 * 10.918646 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold55196ConjectureFinite

end

#print axioms GppThreshold55196ConjectureFinite.threshold_55196_of_bounds
