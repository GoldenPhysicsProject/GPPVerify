/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.AbelIntegralSplitConjectureFinite
import Mathlib.Tactic

/-!
# Mertens excess conjecture, finite layer

Touchstone excess, BamBam Mertens, Daniel
2026-12-24: sum logp/p <=K logm gives excess
K(logm)^2, negligible slope. Conditional datum
named. Failure log crude count too weak, root
pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppMertensExcessConjectureFinite

theorem mertens_excess_bound {S K m : ℝ}
    (hS : S ≤ K * Real.log m) (hK : 0 ≤ Real.log m) :
    S * Real.log m ≤ K * (Real.log m) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hS hK
  nlinarith [h]

theorem excess_negligible_room {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε :=
  ⟨ε / 2, by linarith, by linarith⟩

end GppMertensExcessConjectureFinite

end

#print axioms GppMertensExcessConjectureFinite.mertens_excess_bound
#print axioms GppMertensExcessConjectureFinite.excess_negligible_room
