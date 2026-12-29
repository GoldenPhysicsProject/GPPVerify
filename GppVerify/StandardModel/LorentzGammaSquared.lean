/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Lorentz gamma squared, finite exact values

Dynamics joint (Daniel, 2026-12-28). Squared factor form stated;
rest and two speed values exact. Square-root prose only.
-/

noncomputable section

namespace GppLorentzGammaSq

def gammaSq (beta : ℝ) : ℝ := 1 / (1 - beta ^ 2)

theorem rest : gammaSq 0 = 1 := by
  unfold gammaSq
  norm_num

theorem three_fifths : gammaSq (3 / 5) = 25 / 16 := by
  unfold gammaSq
  norm_num

theorem four_fifths : gammaSq (4 / 5) = 25 / 9 := by
  unfold gammaSq
  norm_num

end GppLorentzGammaSq

end

#print axioms GppLorentzGammaSq.rest
#print axioms GppLorentzGammaSq.three_fifths
#print axioms GppLorentzGammaSq.four_fifths
