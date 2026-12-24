/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SeparationAssemblyConjectureFinite
import Mathlib.Tactic

/-!
# Slope discharge conjecture, finite layer

Touchstone mirror separation, BamBam discharge,
Daniel 2026-12-24: termwise slopeSum >= log 2 theta/sqrt
plus Chebyshev threshold c=1/10 gives
slopeSum >= log 2 (1/10) sqrt N. N=441 audit fixed
head 082bce64 ratio vehicle. Failure log: unused hc
caught, equality phase friction collected.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppSlopeDischargeConjectureFinite

open GppCentreSlopeConjectureFinite
open GppSlopeDivergenceConjectureFinite

theorem slopeSum_ge_tenth_of_threshold {N : ℕ}
    (hN : 0 < N)
    (hslope : Real.log 2 * (Chebyshev.theta N / Real.sqrt N)
      ≤ slopeSum (Nat.primesLE N))
    (hthresh : Real.log (N + 1) + 2 * Real.sqrt N * Real.log N
      ≤ (Real.log 2 - 1 / 10) * N) :
    Real.log 2 * (1 / 10) * Real.sqrt N
      ≤ slopeSum (Nat.primesLE N) :=
  slopeSum_ge_of_threshold hN hslope hthresh

end GppSlopeDischargeConjectureFinite

end

#print axioms GppSlopeDischargeConjectureFinite.slopeSum_ge_tenth_of_threshold
