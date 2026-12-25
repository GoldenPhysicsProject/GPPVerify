/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RatioBound350870ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 1105733 conjecture, finite layer

Touchstone bolder, BamBam c=2/3, Daniel 2026-12-24:
N=1105733 holds margin 0.00539, N=1105732 killed
margin 0.00596 numeric. Conditional bounds named.
Failure log root fix verdict pending. `s = Δ`.
-/

noncomputable section

namespace GppThreshold1105733ConjectureFinite

theorem threshold_1105733_of_bounds
    (hlog : Real.log 1105733 < 13.916020)
    (hlog1 : Real.log 1105734 < 13.916020)
    (hsqrt : Real.sqrt 1105733 < 1051.538397) :
    Real.log (1105733 + 1) + 2 * Real.sqrt 1105733 * Real.log 1105733
      ≤ (Real.log 2 - 2 / 3) * 1105733 := by
  have hterm : 2 * Real.sqrt 1105733 * Real.log 1105733
      ≤ 2 * 1051.538397 * 13.916020 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, Real.log_two_gt_d9]

end GppThreshold1105733ConjectureFinite

end

#print axioms GppThreshold1105733ConjectureFinite.threshold_1105733_of_bounds
