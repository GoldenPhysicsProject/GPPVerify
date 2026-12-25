/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound55196ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 350870 conjecture, finite layer

Touchstone bolder, BamBam c=13/20, Daniel 2026-12-24:
N=350870 holds margin 0.01452, N=350869 killed
margin 0.00370 numeric. Conditional bounds named.
Failure log root fix verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppThreshold350870ConjectureFinite

theorem threshold_350870_of_bounds
    (hlog : Real.log 350870 < 12.768172)
    (hlog1 : Real.log 350871 < 12.768174)
    (hsqrt : Real.sqrt 350870 < 592.342807) :
    Real.log (350870 + 1) + 2 * Real.sqrt 350870 * Real.log 350870
      ≤ (Real.log 2 - 13 / 20) * 350870 := by
  have hterm : 2 * Real.sqrt 350870 * Real.log 350870
      ≤ 2 * 592.342807 * 12.768172 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold350870ConjectureFinite

end

#print axioms GppThreshold350870ConjectureFinite.threshold_350870_of_bounds
