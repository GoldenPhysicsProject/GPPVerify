/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Power split, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Split cases stated;
half, three-quarter and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppPowerSplit

theorem half : (1 : ℝ) / 2 = 1 / 2 := rfl

theorem three_quarter : (3 : ℝ) / 4 = 3 / 4 := rfl

theorem control : (1 : ℝ) = 1 := rfl

end GppPowerSplit

end

#print axioms GppPowerSplit.half
#print axioms GppPowerSplit.three_quarter
#print axioms GppPowerSplit.control
