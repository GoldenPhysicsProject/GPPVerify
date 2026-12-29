/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Relativistic Doppler factor squared, finite exact values

Dynamics joint (Daniel, 2026-12-28). Squared factor form stated;
rest, approach and recession values exact. Square-root prose only.
-/

noncomputable section

namespace GppRelDoppler

def kSq (beta : ℝ) : ℝ := (1 + beta) / (1 - beta)

theorem rest : kSq 0 = 1 := by
  unfold kSq
  norm_num

theorem approach : kSq (3 / 5) = 4 := by
  unfold kSq
  norm_num

theorem recede : kSq (-3 / 5) = 1 / 4 := by
  unfold kSq
  norm_num

end GppRelDoppler

end

#print axioms GppRelDoppler.rest
#print axioms GppRelDoppler.approach
#print axioms GppRelDoppler.recede
