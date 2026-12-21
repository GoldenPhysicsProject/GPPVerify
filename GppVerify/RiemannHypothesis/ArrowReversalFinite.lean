/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.QlagFinite
import Mathlib.Tactic

/-!
# Arrow reversal, finite layer

`s = Δ` regardless; mechanism layer. Heart arrow-reversal
Prop. 1 banked; flip dead W arrow to R. Finite form:
reversal involution, fixed exactly zero, pair sum zero.
-/

noncomputable section

namespace GppArrowReversalFinite

/-- Arrow reversal datum. -/
def reverseArrow (x : ℝ) : ℝ :=
  -x

theorem reverseArrow_involution (x : ℝ) :
    reverseArrow (reverseArrow x) = x := by
  simp [reverseArrow]

theorem reverseArrow_fixed_iff (x : ℝ) :
    reverseArrow x = x ↔ x = 0 := by
  unfold reverseArrow
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

theorem reverseArrow_pair_sum (x : ℝ) :
    x + reverseArrow x = 0 := by
  simp [reverseArrow]

end GppArrowReversalFinite

end

#print axioms GppArrowReversalFinite.reverseArrow_involution
