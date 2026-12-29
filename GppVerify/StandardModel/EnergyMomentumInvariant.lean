/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Energy-momentum invariant, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Invariant form stated in
units c = 1; rest, massless and zero-momentum cases exact.
Relativity prose only.
-/

noncomputable section

namespace GppEnergyMomentum

def invariant (E p : ℝ) : ℝ := E ^ 2 - p ^ 2

theorem rest (m : ℝ) : invariant m 0 = m ^ 2 := by
  unfold invariant
  ring

theorem massless (E : ℝ) : invariant E E = 0 := by
  unfold invariant
  ring

theorem zero_momentum (E : ℝ) : invariant E 0 = E ^ 2 := by
  unfold invariant
  ring

end GppEnergyMomentum

end

#print axioms GppEnergyMomentum.rest
#print axioms GppEnergyMomentum.massless
#print axioms GppEnergyMomentum.zero_momentum
