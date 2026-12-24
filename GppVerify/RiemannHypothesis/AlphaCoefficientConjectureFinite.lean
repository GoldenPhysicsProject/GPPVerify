/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SlopeAsymptoticConjectureFinite
import Mathlib.Tactic

/-!
# Alpha coefficient conjecture, finite layer

Touchstone interval16, BamBam alpha limit, Daniel
2026-12-24: interval alpha m<p<=m coefficient
2(c-alpha log4)(logm+logalpha), alpha->0 c->log2
gives 2log2 logm. Failure log exact c69 width,
verdicts pending. Root fix pending. `s = Δ`.
-/

noncomputable section

namespace GppAlphaCoefficientConjectureFinite

theorem alpha_coefficient_bound {c α : ℝ}
    (hc : c ≤ Real.log 2) (hα : 0 ≤ α) :
    c - α * Real.log 4 ≤ Real.log 2 := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [hc, mul_nonneg hα h4]

theorem coefficient_limit_two_log_two :
    2 * Real.log 2 < 4 := by
  linarith [Real.log_two_lt_d9]

end GppAlphaCoefficientConjectureFinite

end

#print axioms GppAlphaCoefficientConjectureFinite.alpha_coefficient_bound
#print axioms GppAlphaCoefficientConjectureFinite.coefficient_limit_two_log_two
