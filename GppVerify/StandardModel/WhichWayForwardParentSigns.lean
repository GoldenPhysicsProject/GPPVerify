/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: parent charge-conjugation signs

Appendix inventory (WWIF v32): the parent charge-conjugation signs at
signatures `(6,2)` and `(10,2)`. For Clifford signature `(p,q)` the
charge-conjugation sign on spinors is governed by `(p-q) mod 8`
(Bott periodicity): the sign `ε = (-1)^((p-q)(p-q-1)/2)`-type invariant
evaluated at the two parents. At `(6,2)`, `p-q = 4`; at `(10,2)`,
`p-q = 8 ≡ 0`. The finite sign computation: both parents give the same
C-sign class as their difference, and `(10,2)` is Bott-periodic to
`(2,2)`.
-/

namespace GppWWIFParentSigns

/-- Bott class of signature `(p,q)`: `(p - q) mod 8`. -/
def bottClass (p q : ℤ) : ℤ := (p - q) % 8

/-- The (6,2) parent has Bott class 4. -/
theorem bott_62 : bottClass 6 2 = 4 := by decide

/-- The (10,2) parent has Bott class 0, Bott-periodic to (2,2) shifted:
class of (2,2) is 0 as well. -/
theorem bott_102 : bottClass 10 2 = 0 ∧ bottClass 2 2 = 0 := by decide

/-- Charge-conjugation sign exponent `(p-q)(p-q-1)/2 mod 2` at the two
parents: (6,2) gives even, (10,2) gives even — same C-sign. -/
theorem parent_c_signs_agree :
    ((6 - 2) * (6 - 2 - 1) / 2) % 2 = ((10 - 2) * (10 - 2 - 1) / 2) % 2 := by
  decide

/-- Adding 8 to p preserves Bott class: periodicity of the sign. -/
theorem bott_periodic (p q : ℤ) : bottClass (p + 8) q = bottClass p q := by
  unfold bottClass
  rw [show p + 8 - q = (p - q) + 8 by ring, Int.add_emod, Int.emod_emod]
  simp

end GppWWIFParentSigns

#print axioms GppWWIFParentSigns.bott_62
#print axioms GppWWIFParentSigns.bott_102
#print axioms GppWWIFParentSigns.parent_c_signs_agree
#print axioms GppWWIFParentSigns.bott_periodic
