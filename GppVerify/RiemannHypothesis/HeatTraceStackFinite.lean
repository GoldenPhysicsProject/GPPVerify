/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ArrowReversalStackFinite
import Mathlib.Tactic

/-!
# Heat trace stack, finite layer

`s = Δ` regardless; mechanism layer. Heat weight
positive, shadow equal. Finite form.
-/

noncomputable section

namespace GppHeatTraceStackFinite

/-- Heat weight datum. -/
def heatWeight (t γ : ℝ) : ℝ :=
  1 / (1 + t * γ ^ 2)

theorem heatWeight_pos {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    0 < heatWeight t γ := by
  unfold heatWeight
  have h : 0 ≤ t * γ ^ 2 := by positivity
  positivity

theorem heatWeight_shadow (t γ : ℝ) :
    heatWeight t (-γ) = heatWeight t γ := by
  simp [heatWeight]

end GppHeatTraceStackFinite

end

#print axioms GppHeatTraceStackFinite.heatWeight_pos
