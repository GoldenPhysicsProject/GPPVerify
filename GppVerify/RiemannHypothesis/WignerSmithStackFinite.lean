/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WeightSelectionStackFinite
import Mathlib.Tactic

/-!
# Wigner Smith stack, finite layer

`s = Δ` regardless; mechanism layer. Delay nonnegative,
total delay sum. Finite form.
-/

noncomputable section

namespace GppWignerSmithStackFinite

/-- Delay datum. -/
def delayDatum (x : ℝ) : ℝ :=
  x ^ 2

theorem delayDatum_nonneg (x : ℝ) :
    0 ≤ delayDatum x := by
  unfold delayDatum
  positivity

end GppWignerSmithStackFinite

end

#print axioms GppWignerSmithStackFinite.delayDatum_nonneg
