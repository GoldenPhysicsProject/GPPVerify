/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.StandardModel.WhichWayForwardFamilySigns
import GppVerify.StandardModel.WhichWayForwardParentSigns
import Mathlib.Tactic

/-!
# Which Way Is Forward: parent families

The parent signatures `(6,2)` and `(10,2)` against the family sign
pattern: both parents carry the same charge-conjugation sign, the
generation charges are odd in every family, and the anomaly arithmetic
is untouched by the parent choice — the family structure descends from
either parent with the same signs.
-/

namespace GppWWIFParentFamilies

/-- Both parents, same C-sign, odd family charges, cancelling anomalies:
the descent data agree. -/
theorem parent_family_descent :
    ((6 - 2) * (6 - 2 - 1) / 2) % 2 = ((10 - 2) * (10 - 2 - 1) / 2) % 2 ∧
    (∀ p ∈ GppWWIFArithmetic.generation, Odd p.2) ∧
    (GppWWIFArithmetic.generation.map fun p => (p.1 : ℤ) * p.2).sum = 0 :=
  ⟨GppWWIFParentSigns.parent_c_signs_agree,
   GppWWIFArithmetic.all_charges_odd,
   GppWWIFArithmetic.linear_anomaly_cancels⟩

end GppWWIFParentFamilies

#print axioms GppWWIFParentFamilies.parent_family_descent
