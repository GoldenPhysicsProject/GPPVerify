/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LaxPhillipsStackFinite
import Mathlib.Tactic

/-!
# Finite window stack, finite layer

`s = Δ` regardless; mechanism layer. Window width
positive. Finite form.
-/

noncomputable section

namespace GppFiniteWindowStackFinite

/-- Window width datum. -/
def windowWidth (a b : ℝ) : ℝ :=
  b - a

theorem windowWidth_pos {a b : ℝ} (h : a < b) :
    0 < windowWidth a b := by
  unfold windowWidth
  linarith

end GppFiniteWindowStackFinite

end

#print axioms GppFiniteWindowStackFinite.windowWidth_pos
