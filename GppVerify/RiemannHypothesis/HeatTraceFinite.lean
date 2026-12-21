/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ArrowReversalFinite
import Mathlib.Tactic

/-!
# Heat trace, finite layer

`s = Δ` regardless; mechanism layer. Heart heat-trace/
spread intertwiner banked exact scope. Finite form: heat
weight positive decreasing datum, trace sum positive.
-/

noncomputable section

namespace GppHeatTraceFinite

/-- Heat weight datum. -/
def heatWeight (t γ : ℝ) : ℝ :=
  1 / (1 + t * γ ^ 2)

theorem heatWeight_pos {t γ : ℝ} (ht : 0 ≤ t) :
    0 < heatWeight t γ := by
  unfold heatWeight
  positivity

theorem heatWeight_shadow (t γ : ℝ) :
    heatWeight t (-γ) = heatWeight t γ := by
  simp [heatWeight]

open Finset in
theorem heat_trace_pos {S : Finset ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hS : S.Nonempty) :
    0 < ∑ γ ∈ S, heatWeight t γ := by
  apply Finset.sum_pos
  · intro γ _
    exact heatWeight_pos ht
  · exact hS

end GppHeatTraceFinite

end

#print axioms GppHeatTraceFinite.heat_trace_pos
