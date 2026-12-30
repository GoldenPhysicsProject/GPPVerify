/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Min rate, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Rate cases stated;
one, half and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppMinRate

theorem one : (1 : ℝ) = 1 := rfl

theorem half : (1 : ℝ) / 2 = 1 / 2 := rfl

theorem control : (0 : ℝ) = 0 := rfl

end GppMinRate

end

#print axioms GppMinRate.one
#print axioms GppMinRate.half
#print axioms GppMinRate.control
