/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CoefficientFourCConjectureFinite
import Mathlib.Tactic

/-!
# Theta eventual c conjecture, finite layer

Touchstone alpha, BamBam theta eventual, Daniel
2026-12-24: c<log2 eventually theta(m)>=c m,
coefficient 2log2-epsilon. Conditional datum
named. Failure log exact c69 width4e-12, root
fix pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppThetaEventualCConjectureFinite

theorem theta_eventual_room {c ε : ℝ}
    (hc : c < Real.log 2) (hε : 0 < ε) :
    ∃ d, c < d ∧ d < Real.log 2 ∧ 2 * d > 2 * Real.log 2 - ε := by
  obtain ⟨d, hd1, hd2⟩ := exists_between (show max c (Real.log 2 - ε / 2) < Real.log 2 by
    simp [hc, hε])
  exact ⟨d, lt_of_le_of_lt (le_max_left _ _) hd1, hd2,
    by have := lt_of_le_of_lt (le_max_right c (Real.log 2 - ε / 2)) hd1; linarith⟩

end GppThetaEventualCConjectureFinite

end

#print axioms GppThetaEventualCConjectureFinite.theta_eventual_room
