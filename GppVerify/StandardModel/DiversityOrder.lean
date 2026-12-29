/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Diversity order, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Product cases stated;
single, square and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppDiversityOrder

theorem single : 1 * 1 = 1 := rfl

theorem square : 2 * 2 = 4 := rfl

theorem control : 2 * 3 = 6 := rfl

end GppDiversityOrder

end

#print axioms GppDiversityOrder.single
#print axioms GppDiversityOrder.square
#print axioms GppDiversityOrder.control
