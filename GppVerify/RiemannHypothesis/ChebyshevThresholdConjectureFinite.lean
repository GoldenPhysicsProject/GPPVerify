/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.DensityDischargeConjectureFinite
import Mathlib.Tactic

/-!
# Chebyshev threshold conjecture, finite layer

Touchstone termwise growth, BamBam threshold,
Daniel 2026-12-24: explicit threshold condition
log(N+1) + 2 sqrt N log N <= (log 2 - c) N gives
theta N >= c N, centre D >= c sqrt N vehicle.
Failure log: Mertens wrong vehicle collected;
numeric threshold N is log-bound work, condition
exact form first. `s = Δ` regardless.
-/

noncomputable section

namespace GppChebyshevThresholdConjectureFinite

theorem theta_ge_of_threshold {N : ℕ} {c : ℝ}
    (h : Real.log (N + 1) + 2 * Real.sqrt N * Real.log N
      ≤ (Real.log 2 - c) * N) :
    c * N ≤ Chebyshev.theta N := by
  have hθ := Chebyshev.theta_ge N
  have hN : (0 : ℝ) ≤ N := by positivity
  nlinarith [hθ, h, hN]

theorem centre_growth_of_threshold {N : ℕ} {c : ℝ}
    (hN : 0 < N)
    (h : Real.log (N + 1) + 2 * Real.sqrt N * Real.log N
      ≤ (Real.log 2 - c) * N) :
    c * Real.sqrt N ≤ Chebyshev.theta N / Real.sqrt N := by
  have hθ := theta_ge_of_threshold h
  have hs : 0 < Real.sqrt N :=
    Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [le_div_iff₀ hs]
  have hsq : Real.sqrt N * Real.sqrt N = N :=
    Real.mul_self_sqrt (by positivity)
  rw [mul_assoc, hsq]
  exact hθ

end GppChebyshevThresholdConjectureFinite

end

#print axioms GppChebyshevThresholdConjectureFinite.centre_growth_of_threshold
