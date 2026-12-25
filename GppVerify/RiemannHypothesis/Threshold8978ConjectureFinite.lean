/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound3051ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 8978 conjecture, finite layer

Touchstone smooth anchor, BamBam c=1/2, Daniel
2026-12-24: N=8978 holds margin 0.00082, N=8977
killed margin 0.075 numeric. Extremely tight,
log9000 anchor second-order ratio datum named.
Failure log first-order ratio insufficient, exp
series clue; root fix verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppThreshold8978ConjectureFinite

theorem threshold_8978_of_bounds
    (hlog : Real.log 8978 < 9.102533)
    (hlog1 : Real.log 8979 < 9.102645)
    (hsqrt : Real.sqrt 8978 < 94.752309) :
    Real.log (8978 + 1) + 2 * Real.sqrt 8978 * Real.log 8978
      ≤ (Real.log 2 - 1 / 2) * 8978 := by
  have hterm : 2 * Real.sqrt 8978 * Real.log 8978
      ≤ 2 * 94.752309 * 9.102533 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold8978ConjectureFinite

end

#print axioms GppThreshold8978ConjectureFinite.threshold_8978_of_bounds
