/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.MertensDifferenceBoundConjectureFinite
import Mathlib.Tactic

/-!
# Mertens window conjecture, finite layer

Touchstone Mertens window, BamBam assembly,
Daniel 2026-12-24: Mertens facts together.
Conditional datum named. Failure log fix queued,
PNT absent. `s = Δ` regardless.
-/

noncomputable section

namespace GppMertensWindowConjectureFinite

theorem mertens_window {ratio s bound ε : ℝ}
    (hr : |ratio - 1| ≤ ε) (hs : bound ≤ s) :
    |ratio - 1| ≤ ε ∧ bound ≤ s :=
  ⟨hr, hs⟩

theorem window_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppMertensWindowConjectureFinite

end

#print axioms GppMertensWindowConjectureFinite.mertens_window
#print axioms GppMertensWindowConjectureFinite.window_room
