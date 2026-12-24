/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.EventualRatioConjectureFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Log little o sqrt conjecture, finite layer

Touchstone limit assembly, BamBam eventual, Daniel
2026-12-24: log =o sqrt atTop via rpow half,
ratio eventually small. Failure log exact c69
needs log2 width 4e-12. Root fix pending.
`s = Δ` regardless.
-/

noncomputable section

open Filter Asymptotics

namespace GppLogLittleOSqrtConjectureFinite

theorem log_isLittleO_sqrt :
    Real.log =o[atTop] fun x => Real.sqrt x := by
  have h := Real.isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [Real.sqrt_eq_rpow]

end GppLogLittleOSqrtConjectureFinite

end

#print axioms GppLogLittleOSqrtConjectureFinite.log_isLittleO_sqrt
