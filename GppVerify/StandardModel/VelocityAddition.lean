/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Relativistic velocity addition, finite exact values

Dynamics joint (Daniel, 2026-12-28). Addition form stated;
identity, equal-speed and opposite values exact. Rapidity prose
only.
-/

noncomputable section

namespace GppVelocityAddition

def addBeta (b1 b2 : ℝ) : ℝ := (b1 + b2) / (1 + b1 * b2)

theorem identity (b : ℝ) : addBeta b 0 = b := by
  unfold addBeta
  norm_num

theorem equal_half : addBeta (1 / 2) (1 / 2) = 4 / 5 := by
  unfold addBeta
  norm_num

theorem opposite (b : ℝ) (hb : 1 - b ^ 2 ≠ 0) :
    addBeta b (-b) = 0 := by
  unfold addBeta
  field_simp
  simp

end GppVelocityAddition

end

#print axioms GppVelocityAddition.identity
#print axioms GppVelocityAddition.equal_half
#print axioms GppVelocityAddition.opposite
