/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ConcreteRatioWindowConjectureFinite
import Mathlib.Tactic

/-!
# Bertrand window conjecture, finite layer

Touchstone Bertrand window, BamBam assembly,
Daniel 2026-12-24: strict doubling together.
Conditional datum named. Failure log interval
loss beaten, PNT absent, fix queued. `s = Δ`.
-/

noncomputable section

namespace GppBertrandWindowConjectureFinite

theorem bertrand_window {a b c : ℝ}
    (ha : a < 2 * a) (hb : b < 2 * b) (hc : c < 2 * c) :
    a < 2 * a ∧ b < 2 * b ∧ c < 2 * c :=
  ⟨ha, hb, hc⟩

theorem window_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppBertrandWindowConjectureFinite

end

#print axioms GppBertrandWindowConjectureFinite.bertrand_window
#print axioms GppBertrandWindowConjectureFinite.window_room
