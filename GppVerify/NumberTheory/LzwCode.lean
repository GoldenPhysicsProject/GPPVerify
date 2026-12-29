/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# LZW code, finite exact cases

Langlands joint (Daniel, 2026-12-28). Next-code values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppLzwCode

def nextCode (added : ℕ) : ℕ := 256 + added

theorem add_one : nextCode 1 = 257 := rfl

theorem add_two : nextCode 2 = 258 := rfl

theorem control : nextCode 0 = 256 := rfl

end GppLzwCode

end

#print axioms GppLzwCode.add_one
#print axioms GppLzwCode.add_two
#print axioms GppLzwCode.control
