/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Beta factor, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Beta form stated;
zero, one and three cases exact. Optics prose only.
-/

noncomputable section

namespace GppBetaFactor

def beta (F : ℝ) : ℝ := F / (F + 1)

theorem zero : beta 0 = 0 := by
  unfold beta
  ring

theorem one : beta 1 = 1 / 2 := by
  unfold beta
  ring

theorem three : beta 3 = 3 / 4 := by
  unfold beta
  ring

end GppBetaFactor

end

#print axioms GppBetaFactor.zero
#print axioms GppBetaFactor.one
#print axioms GppBetaFactor.three
