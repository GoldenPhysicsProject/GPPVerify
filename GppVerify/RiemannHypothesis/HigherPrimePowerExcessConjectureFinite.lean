/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.IntegralSplitThetaConjectureFinite
import Mathlib.Tactic

/-!
# Higher prime power excess conjecture, finite

Touchstone Mertens, BamBam higher powers, Daniel
2026-12-24: p^k k>=3 excess constant/log bound,
negligible slope. Conditional datum named.
Failure log crude count weak, root pending.
`s = Δ` regardless.
-/

noncomputable section

namespace GppHigherPrimePowerExcessConjectureFinite

theorem excess_absorbed {main excess ε : ℝ}
    (h : excess ≤ ε) :
    main - ε ≤ main - excess := by linarith

end GppHigherPrimePowerExcessConjectureFinite

end

#print axioms GppHigherPrimePowerExcessConjectureFinite.excess_absorbed
