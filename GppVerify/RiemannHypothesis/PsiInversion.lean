/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BoundaryFluxDictionary
import Mathlib.Tactic

/-!
# Psi inversion

Literal scope: packet coefficient, inner and outer shells.
-/

namespace GppPsiInversion

/-- Coefficient from inner shell equals outer. -/
theorem psi_inner_eq_outer {S : Finset ℝ} {p : ℝ}
    (hpS : p ∈ S) (hp : 1 < p) :
    (∫ x in (1 / p)..(1 : ℝ), x⁻¹) / Real.sqrt p =
      GppWavePacket.Ψ S p := by
  rw [GppBoundaryFluxDictionary.psi_eq_shell hpS hp,
    GppHaarShell.shells_equal hp]

end GppPsiInversion

#print axioms GppPsiInversion.psi_inner_eq_outer
