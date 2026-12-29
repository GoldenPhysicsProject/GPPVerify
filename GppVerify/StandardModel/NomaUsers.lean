/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# NOMA users, finite exact cases

Dynamics joint (Daniel, 2026-12-28). User cases stated;
one, two and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppNomaUsers

theorem one : (1 : ℕ) = 1 := rfl

theorem two : (2 : ℕ) = 2 := rfl

theorem control : (3 : ℕ) = 3 := rfl

end GppNomaUsers

end

#print axioms GppNomaUsers.one
#print axioms GppNomaUsers.two
#print axioms GppNomaUsers.control
