/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Slope efficiency, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Output form stated;
threshold, unit excess and double excess cases exact. Optics prose only.
-/

noncomputable section

namespace GppSlopeEfficiency

def output (eta pump threshold : ℝ) : ℝ := eta * (pump - threshold)

theorem threshold (eta threshold : ℝ) : output eta threshold threshold = 0 := by
  unfold output
  ring

theorem unit_excess (eta threshold : ℝ) :
    output eta (threshold + 1) threshold = eta := by
  unfold output
  ring

theorem double_excess (eta threshold : ℝ) :
    output eta (threshold + 2) threshold = 2 * eta := by
  unfold output
  ring

end GppSlopeEfficiency

end

#print axioms GppSlopeEfficiency.threshold
#print axioms GppSlopeEfficiency.unit_excess
#print axioms GppSlopeEfficiency.double_excess
