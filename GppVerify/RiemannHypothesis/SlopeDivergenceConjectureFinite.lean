/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThresholdThousandConjectureFinite
import Mathlib.Tactic

/-!
# Slope divergence conjecture, finite layer

Touchstone slope growth, BamBam assembly, Daniel
2026-12-24: slopeSum >= log 2 * theta N / sqrt N
termwise plus Chebyshev threshold c gives
slopeSum >= log 2 * c * sqrt N, transversal slope
diverges. Failure log exact batch collected.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppSlopeDivergenceConjectureFinite

open GppCentreSlopeConjectureFinite
open GppChebyshevThresholdConjectureFinite

theorem slopeSum_ge_of_threshold {N : ℕ} {c : ℝ}
    (hN : 0 < N)
    (hslope : Real.log 2 * (Chebyshev.theta N / Real.sqrt N)
      ≤ slopeSum (Nat.primesLE N))
    (hthresh : Real.log (N + 1) + 2 * Real.sqrt N * Real.log N
      ≤ (Real.log 2 - c) * N) :
    Real.log 2 * c * Real.sqrt N ≤ slopeSum (Nat.primesLE N) := by
  have hgrowth := centre_growth_of_threshold hN hthresh
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.log 2 * (c * Real.sqrt N)
      ≤ Real.log 2 * (Chebyshev.theta N / Real.sqrt N) :=
    mul_le_mul_of_nonneg_left hgrowth hlog2
  linarith [h1, hslope]

end GppSlopeDivergenceConjectureFinite

end

#print axioms GppSlopeDivergenceConjectureFinite.slopeSum_ge_of_threshold
