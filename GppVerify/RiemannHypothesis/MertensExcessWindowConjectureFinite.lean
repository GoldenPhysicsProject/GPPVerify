/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.MertensExcessBoundConjectureFinite
import Mathlib.Tactic

/-!
# Mertens excess window conjecture, finite layer

Touchstone excess window, BamBam assembly, Daniel
2026-12-24: excess nonnegative bounded window.
Conditional datum named. Failure log exact c69
width, PNT absent, fix queued. `s = Δ`.
-/

noncomputable section

namespace GppMertensExcessWindowConjectureFinite

theorem mertens_excess_window {excess K : ℝ}
    (hlo : 0 ≤ excess) (hhi : excess ≤ K) :
    0 ≤ excess ∧ excess ≤ K :=
  ⟨hlo, hhi⟩

theorem excess_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppMertensExcessWindowConjectureFinite

end

#print axioms GppMertensExcessWindowConjectureFinite.mertens_excess_window
#print axioms GppMertensExcessWindowConjectureFinite.excess_room
