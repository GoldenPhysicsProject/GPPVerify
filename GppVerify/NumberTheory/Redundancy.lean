/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Redundancy, finite exact cases

Langlands joint (Daniel, 2026-12-28). Redundancy form stated;
unit, half and zero cases exact. Information prose only.
-/

noncomputable section

namespace GppRedundancy

def redundancy (rate : ℝ) : ℝ := 1 - rate

theorem unit : redundancy 1 = 0 := by
  unfold redundancy
  ring

theorem half : redundancy (1 / 2) = 1 / 2 := by
  unfold redundancy
  ring

theorem zero : redundancy 0 = 1 := by
  unfold redundancy
  ring

end GppRedundancy

end

#print axioms GppRedundancy.unit
#print axioms GppRedundancy.half
#print axioms GppRedundancy.zero
