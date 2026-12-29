/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Weyl group of A2, finite reflection form

Langlands joint (Daniel, 2026-12-28). Simple reflections as
coordinate swaps; involutions, braid relation, product order and
distinctness exact. Weyl prose only.
-/

noncomputable section

namespace GppWeylA2

def s1 (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.2.1, x.1, x.2.2)
def s2 (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1, x.2.2, x.2.1)

theorem s1_involution (x : ℤ × ℤ × ℤ) : s1 (s1 x) = x := by
  obtain ⟨a, b, c⟩ := x
  rfl

theorem s2_involution (x : ℤ × ℤ × ℤ) : s2 (s2 x) = x := by
  obtain ⟨a, b, c⟩ := x
  rfl

theorem braid (x : ℤ × ℤ × ℤ) :
    s1 (s2 (s1 x)) = s2 (s1 (s2 x)) := by
  obtain ⟨a, b, c⟩ := x
  rfl

theorem product_order :
    s1 (s2 (s1 (s2 (s1 (s2 (1, 2, 3)))))) = (1, 2, 3) := by
  decide

theorem control_distinct : s1 (1, 2, 3) ≠ s2 (1, 2, 3) := by
  decide

end GppWeylA2

end

#print axioms GppWeylA2.s1_involution
#print axioms GppWeylA2.s2_involution
#print axioms GppWeylA2.braid
#print axioms GppWeylA2.product_order
#print axioms GppWeylA2.control_distinct
