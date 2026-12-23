/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.QlagStackFinite
import Mathlib.Tactic

/-!
# Arrow reversal stack, finite layer

`s = Δ` regardless; mechanism layer. Arrow reversal
involution fixed zero. Finite form.
-/

noncomputable section

namespace GppArrowReversalStackFinite

/-- Reverse arrow datum. -/
def reverseArrow (x : ℝ) : ℝ :=
  -x

theorem reverseArrow_involutive (x : ℝ) :
    reverseArrow (reverseArrow x) = x := by
  unfold reverseArrow
  ring

theorem reverseArrow_fixed_iff {x : ℝ} :
    reverseArrow x = x ↔ x = 0 := by
  unfold reverseArrow
  constructor <;> intro h <;> linarith

end GppArrowReversalStackFinite

end

#print axioms GppArrowReversalStackFinite.reverseArrow_involutive
