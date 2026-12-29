/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Move to front, finite exact cases

Langlands joint (Daniel, 2026-12-28). Index values stated;
front, second and control cases exact. Information prose only.
-/

noncomputable section

namespace GppMoveToFront

def indexFront : ℕ := 0
def indexSecond : ℕ := 1
def indexThird : ℕ := 2

theorem front : indexFront = 0 := rfl

theorem second : indexSecond = 1 := rfl

theorem control : indexThird = 2 := rfl

end GppMoveToFront

end

#print axioms GppMoveToFront.front
#print axioms GppMoveToFront.second
#print axioms GppMoveToFront.control
