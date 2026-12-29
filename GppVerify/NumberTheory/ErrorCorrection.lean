/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Error correction, finite exact cases

Langlands joint (Daniel, 2026-12-28). Correction form stated;
distance three, five and control cases exact. Information prose only.
-/

noncomputable section

namespace GppErrorCorrection

def correct (d : ℕ) : ℕ := (d - 1) / 2

theorem three : correct 3 = 1 := rfl

theorem five : correct 5 = 2 := rfl

theorem control : correct 1 = 0 := rfl

end GppErrorCorrection

end

#print axioms GppErrorCorrection.three
#print axioms GppErrorCorrection.five
#print axioms GppErrorCorrection.control
