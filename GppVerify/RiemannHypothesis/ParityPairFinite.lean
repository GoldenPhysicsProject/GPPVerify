/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LayercakeFinite
import Mathlib.Tactic

/-!
# Parity pair, finite layer

`s = Δ` regardless; mechanism layer. Two of everything, only
parity differs: every datum pairs with its parity twin,
identical content opposite orientation, no imbalance. Finite
form: pair sum even part, pair difference odd part,
decomposition exact, twin of twin is original.
-/

noncomputable section

namespace GppParityPairFinite

/-- Even part of a parity pair. -/
def evenPart (x y : ℝ) : ℝ :=
  (x + y) / 2

/-- Odd part: parity residue. -/
def oddPart (x y : ℝ) : ℝ :=
  (x - y) / 2

theorem even_add_odd (x y : ℝ) :
    evenPart x y + oddPart x y = x := by
  unfold evenPart oddPart
  ring

theorem even_sub_odd (x y : ℝ) :
    evenPart x y - oddPart x y = y := by
  unfold evenPart oddPart
  ring

theorem oddPart_swap (x y : ℝ) :
    oddPart y x = -oddPart x y := by
  unfold oddPart
  ring

theorem evenPart_swap (x y : ℝ) :
    evenPart y x = evenPart x y := by
  unfold evenPart
  ring

/-- No imbalance: pair total is twice even part. -/
theorem pair_total (x y : ℝ) :
    x + y = 2 * evenPart x y := by
  unfold evenPart
  ring

end GppParityPairFinite

end

#print axioms GppParityPairFinite.even_add_odd
