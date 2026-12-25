/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ConcreteSeparation68ConjectureFinite
import Mathlib.Tactic

/-!
# Threshold 16668023 conjecture, finite layer

Touchstone bolder, BamBam c=137/200, Daniel
2026-12-24: N=16668023 holds margin 0.00128,
N=16668022 killed margin 0.00230 numeric.
Conditional bounds named. Failure log root fix
verdict pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThreshold16668023ConjectureFinite

theorem threshold_16668023_of_bounds
    (hlog : Real.log 16668023 < 16.62900266)
    (hlog1 : Real.log 16668024 < 16.62900272)
    (hlog2 : (0.69314718055 : ℝ) < Real.log 2)
    (hsqrt : Real.sqrt 16668023 < 4082.64901749) :
    Real.log (16668023 + 1) + 2 * Real.sqrt 16668023 * Real.log 16668023
      ≤ (Real.log 2 - 137 / 200) * 16668023 := by
  have hterm : 2 * Real.sqrt 16668023 * Real.log 16668023
      ≤ 2 * 4082.64901749 * 16.62900266 := by
    apply mul_le_mul _ hlog.le
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hsqrt]
  norm_num only [Nat.cast_ofNat]
  linarith [hlog1, hterm, hlog2]

end GppThreshold16668023ConjectureFinite

end

#print axioms GppThreshold16668023ConjectureFinite.threshold_16668023_of_bounds
