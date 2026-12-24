/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PNTCoefficientFourConjectureFinite
import Mathlib.Tactic

/-!
# Multiplicity excess conjecture, finite layer

Touchstone summable, BamBam multiplicity, Daniel
2026-12-24: k<=logm/log2 gives excess
O((logm)^2). Conditional datum named. Failure
log crude count weak, root pending. `s = Δ`.
-/

noncomputable section

namespace GppMultiplicityExcessConjectureFinite

theorem multiplicity_excess_bound {S K m : ℝ}
    (hS : S ≤ K * Real.log m) (hlog : 0 ≤ Real.log m) :
    S * Real.log m ≤ K * (Real.log m) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hS hlog
  nlinarith [h]

theorem multiplicity_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppMultiplicityExcessConjectureFinite

end

#print axioms GppMultiplicityExcessConjectureFinite.multiplicity_excess_bound
#print axioms GppMultiplicityExcessConjectureFinite.multiplicity_room
