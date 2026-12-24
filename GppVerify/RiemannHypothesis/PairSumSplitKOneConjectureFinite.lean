/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LambdaPairExcessBoundConjectureFinite
import Mathlib.Tactic

/-!
# Pair sum split k one conjecture, finite layer

Touchstone pair terms, BamBam split, Daniel
2026-12-24: pair sum k=1 prime + k>=2 excess.
Conditional datum named. Failure log interval
loss beaten, root pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppPairSumSplitKOneConjectureFinite

theorem pair_split_net {total prime excess : ℝ}
    (h : total = prime + excess) :
    total - excess = prime := by linarith

theorem split_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppPairSumSplitKOneConjectureFinite

end

#print axioms GppPairSumSplitKOneConjectureFinite.pair_split_net
#print axioms GppPairSumSplitKOneConjectureFinite.split_room
