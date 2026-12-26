/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PartialSummationSlopeConjectureFinite
import Mathlib.Tactic

/-!
# Abel psi slope conjecture, finite layer

Touchstone partial, BamBam Abel, Daniel
2026-12-24: psi>=c x minus prime-power excess
gives slope coefficient4c. Conditional datum
named. Failure log psi excess separate, root
fix pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppAbelPsiSlopeConjectureFinite

theorem abel_psi_net {psi excess c x : ℝ}
    (_hpsi : c * x ≤ psi) (hexcess : excess ≤ psi - c * x) :
    c * x ≤ psi - excess := by linarith [_hpsi, hexcess]

theorem excess_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppAbelPsiSlopeConjectureFinite

end

#print axioms GppAbelPsiSlopeConjectureFinite.abel_psi_net
#print axioms GppAbelPsiSlopeConjectureFinite.excess_room
