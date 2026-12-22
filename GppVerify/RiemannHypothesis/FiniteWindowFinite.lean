/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LaxPhillipsFinite
import Mathlib.Tactic

/-!
# Finite window, finite layer

`s = Δ` regardless; mechanism layer. Heart finite-window
identity banked; fixed-window no-amplification bound is
prime-side estimate. Finite form: window sum bound datum,
window width positive.
-/

noncomputable section

namespace GppFiniteWindowFinite

/-- Window width datum. -/
def windowWidth (a b : ℝ) : ℝ :=
  b - a

theorem windowWidth_pos {a b : ℝ} (h : a < b) :
    0 < windowWidth a b := by
  unfold windowWidth
  linarith

open Finset in
theorem window_sum_nonneg {S : Finset ℝ} {f : ℝ → ℝ}
    (h : ∀ γ ∈ S, 0 ≤ f γ) :
    0 ≤ ∑ γ ∈ S, f γ :=
  Finset.sum_nonneg h

end GppFiniteWindowFinite

end

#print axioms GppFiniteWindowFinite.windowWidth_pos
