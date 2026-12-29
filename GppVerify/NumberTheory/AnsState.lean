/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# ANS state, finite exact cases

Langlands joint (Daniel, 2026-12-28). State values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppAnsState

def update (state symbol : ℕ) : ℕ := state * symbol

theorem four_two : update 4 2 = 8 := rfl

theorem one_two : update 1 2 = 2 := rfl

theorem control : update 0 2 = 0 := rfl

end GppAnsState

end

#print axioms GppAnsState.four_two
#print axioms GppAnsState.one_two
#print axioms GppAnsState.control
