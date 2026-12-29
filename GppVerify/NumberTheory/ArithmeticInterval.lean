/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Arithmetic interval, finite exact cases

Langlands joint (Daniel, 2026-12-28). Width values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppArithmeticInterval

theorem half_half : (1 : ℝ) / 2 * (1 / 2) = 1 / 4 := by ring

theorem unit : (1 : ℝ) * 1 = 1 := by ring

theorem control : (1 : ℝ) / 2 * (1 / 4) = 1 / 8 := by ring

end GppArithmeticInterval

end

#print axioms GppArithmeticInterval.half_half
#print axioms GppArithmeticInterval.unit
#print axioms GppArithmeticInterval.control
