/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Burrows Wheeler, finite exact cases

Langlands joint (Daniel, 2026-12-28). Rotation values stated;
four, one and control cases exact. Information prose only.
-/

noncomputable section

namespace GppBurrowsWheeler

def rotations (length : ℕ) : ℕ := length

theorem four : rotations 4 = 4 := rfl

theorem one : rotations 1 = 1 := rfl

theorem control : rotations 0 = 0 := rfl

end GppBurrowsWheeler

end

#print axioms GppBurrowsWheeler.four
#print axioms GppBurrowsWheeler.one
#print axioms GppBurrowsWheeler.control
