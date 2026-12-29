/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# QAM bits, finite exact cases

Langlands joint (Daniel, 2026-12-28). Bits values stated;
16-QAM, 64-QAM and control cases exact. Information prose only.
-/

noncomputable section

namespace GppQAMBits

def bits16 : ℕ := 4
def bits64 : ℕ := 6

theorem qam16 : bits16 = 4 := rfl

theorem qam64 : bits64 = 6 := rfl

theorem control : bits64 ≠ bits16 := by
  unfold bits64 bits16
  norm_num

end GppQAMBits

end

#print axioms GppQAMBits.qam16
#print axioms GppQAMBits.qam64
#print axioms GppQAMBits.control
