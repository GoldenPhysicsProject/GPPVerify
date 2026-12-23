/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LayercakeStackFinite
import Mathlib.Tactic

/-!
# Parity pair stack, finite layer

`s = Δ` regardless; mechanism layer. Two of everything,
only parity differs, no imbalance. Finite form: even/odd
decomposition exact.
-/

noncomputable section

namespace GppParityPairStackFinite

/-- Even part datum. -/
def evenPart (x y : ℝ) : ℝ :=
  (x + y) / 2

/-- Odd part datum. -/
def oddPart (x y : ℝ) : ℝ :=
  (x - y) / 2

theorem decomposition_exact (x y : ℝ) :
    evenPart x y + oddPart x y = x := by
  unfold evenPart oddPart
  ring

theorem odd_flip (x y : ℝ) :
    oddPart y x = -oddPart x y := by
  unfold oddPart
  ring

end GppParityPairStackFinite

end

#print axioms GppParityPairStackFinite.decomposition_exact
