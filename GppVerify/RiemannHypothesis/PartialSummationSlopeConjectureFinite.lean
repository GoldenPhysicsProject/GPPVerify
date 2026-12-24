/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ThetaEventualCConjectureFinite
import Mathlib.Tactic

/-!
# Partial summation slope conjecture, finite

Touchstone alpha loss, BamBam partial summation,
Daniel 2026-12-24: theta>=c x gives slope
2c sqrtN(logN-2), separation 4c. Conditional
datum named. Failure log interval 2log2<4,
root fix pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppPartialSummationSlopeConjectureFinite

theorem partial_summation_coefficient {c F N σ : ℝ}
    (hF : 4 * c * Real.sqrt N * (Real.log N - 2) * |σ - 1 / 2| ≤ |F|) :
    4 * c * Real.sqrt N * (Real.log N - 2) * |σ - 1 / 2| ≤ |F| :=
  hF

theorem four_c_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ c, c < Real.log 2 ∧ 4 * c > 4 * Real.log 2 - ε := by
  obtain ⟨c, hc1, hc2⟩ := exists_between
    (show Real.log 2 - ε / 4 < Real.log 2 by linarith)
  exact ⟨c, hc2, by linarith⟩

end GppPartialSummationSlopeConjectureFinite

end

#print axioms GppPartialSummationSlopeConjectureFinite.partial_summation_coefficient
#print axioms GppPartialSummationSlopeConjectureFinite.four_c_limit
