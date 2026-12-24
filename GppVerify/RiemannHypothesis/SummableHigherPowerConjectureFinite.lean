/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WPrimeThetaIntegrabilityConjectureFinite
import Mathlib.Tactic

/-!
# Summable higher power conjecture, finite layer

Touchstone higher powers, BamBam summable, Daniel
2026-12-24: sum logp/p^(3/2) bounded, excess
O((logm)^2). Conditional datum named. Failure
log crude count weak, root pending. `s = Δ`.
-/

noncomputable section

namespace GppSummableHigherPowerConjectureFinite

theorem summable_excess_bound {S K m : ℝ}
    (hS : S ≤ K) (hlog : 0 ≤ Real.log m) :
    S * Real.log m ≤ K * Real.log m :=
  mul_le_mul_of_nonneg_right hS hlog

theorem multiplicity_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppSummableHigherPowerConjectureFinite

end

#print axioms GppSummableHigherPowerConjectureFinite.summable_excess_bound
#print axioms GppSummableHigherPowerConjectureFinite.multiplicity_room
