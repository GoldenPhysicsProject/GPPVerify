/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.AbelIntegralLowerConjectureFinite
import Mathlib.Tactic

/-!
# Abel integral split conjecture, finite layer

Touchstone lower assembly, BamBam split, Daniel
2026-12-24: split max(e^2,Ntheta), constant
error absorbed eventual coefficient4c.
Conditional datum named. Failure log interval
loss, root pending. `s = Δ` regardless.
-/

noncomputable section

namespace GppAbelIntegralSplitConjectureFinite

theorem split_error_absorbed {main error ε : ℝ}
    (herror : error ≤ ε) :
    main - ε ≤ main - error := by linarith

theorem split_point_ge {N : ℝ} :
    Real.exp 2 ≤ max (Real.exp 2) N :=
  le_max_left _ _

end GppAbelIntegralSplitConjectureFinite

end

#print axioms GppAbelIntegralSplitConjectureFinite.split_error_absorbed
#print axioms GppAbelIntegralSplitConjectureFinite.split_point_ge
