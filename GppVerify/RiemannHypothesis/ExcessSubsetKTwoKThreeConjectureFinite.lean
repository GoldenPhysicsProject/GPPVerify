/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ExcessKTwoBoundConjectureFinite
import Mathlib.Tactic

/-!
# Excess subset k two k three conjecture, finite

Touchstone excess assembly, BamBam subset, Daniel
2026-12-24: excess k=2 plus k>=3 bound.
Conditional datum named. Failure log coefficient4
finite killed, root pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppExcessSubsetKTwoKThreeConjectureFinite

theorem excess_subset_bound {x y K m : ℝ}
    (hx : x ≤ K * (Real.log m) ^ 2)
    (hy : y ≤ K * (Real.log m) ^ 2) :
    x + y ≤ 2 * K * (Real.log m) ^ 2 := by linarith

theorem subset_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppExcessSubsetKTwoKThreeConjectureFinite

end

#print axioms GppExcessSubsetKTwoKThreeConjectureFinite.excess_subset_bound
#print axioms GppExcessSubsetKTwoKThreeConjectureFinite.subset_room
