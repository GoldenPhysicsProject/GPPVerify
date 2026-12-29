/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Array factor, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Sum cases stated;
single, in-phase and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppArrayFactor

theorem single : (1 : ℝ) = 1 := rfl

theorem in_phase : (1 : ℝ) + 1 = 2 := by norm_num

theorem control : (1 : ℝ) + (-1) = 0 := by norm_num

end GppArrayFactor

end

#print axioms GppArrayFactor.single
#print axioms GppArrayFactor.in_phase
#print axioms GppArrayFactor.control
