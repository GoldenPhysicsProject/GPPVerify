/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Erasure correction, finite exact cases

Langlands joint (Daniel, 2026-12-28). Erasure form stated;
distance three, five and control cases exact. Information prose only.
-/

noncomputable section

namespace GppErasureCorrection

def erasures (d : ℕ) : ℕ := d - 1

theorem three : erasures 3 = 2 := rfl

theorem five : erasures 5 = 4 := rfl

theorem control : erasures 1 = 0 := rfl

end GppErasureCorrection

end

#print axioms GppErasureCorrection.three
#print axioms GppErasureCorrection.five
#print axioms GppErasureCorrection.control
