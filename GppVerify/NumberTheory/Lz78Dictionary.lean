/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# LZ78 dictionary, finite exact cases

Langlands joint (Daniel, 2026-12-28). Entry counts stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppLz78Dictionary

def entries (added : ℕ) : ℕ := 1 + added

theorem add_one : entries 1 = 2 := rfl

theorem add_two : entries 2 = 3 := rfl

theorem control : entries 0 = 1 := rfl

end GppLz78Dictionary

end

#print axioms GppLz78Dictionary.add_one
#print axioms GppLz78Dictionary.add_two
#print axioms GppLz78Dictionary.control
