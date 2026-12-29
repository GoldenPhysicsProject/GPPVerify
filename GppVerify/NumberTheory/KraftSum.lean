/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Kraft sum, finite exact cases

Langlands joint (Daniel, 2026-12-28). Sum values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppKraftSum

theorem case12 : (1 : ℝ) / 2 + 1 / 4 = 3 / 4 := by ring

theorem case11 : (1 : ℝ) / 2 + 1 / 2 = 1 := by ring

theorem control : (1 : ℝ) / 2 + 1 / 2 + 1 / 2 = 3 / 2 := by ring

end GppKraftSum

end

#print axioms GppKraftSum.case12
#print axioms GppKraftSum.case11
#print axioms GppKraftSum.control
