/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: coordinate signature scan

Appendix inventory (WWIF v32): coordinate-bivector realizations of the
orientation algebra exist only at signature `(2,2)`. Finite scan: a
coordinate sign assignment on four directions realizes the orientation
algebra when the volume sign is `+1` (chi squared trivially, deck even)
and the bivector signs split evenly; among signatures `(p, 4-p)` only
`p = 2` qualifies.
-/

namespace GppWWIFSignatureScan

/-- Signatures of total dimension 4: (p, 4-p) for p = 0..4. The scan
predicate: p plus-signs, 4-p minus-signs, balanced bivectors p = 4-p
(which forces p = 2, volume sign (-1)^(4-p) = +1). -/
def realizes (p : ℕ) : Prop := p ≤ 4 ∧ p = 4 - p

theorem only_22 : ∀ p ≤ 4, realizes p ↔ p = 2 := by
  intro p hp
  unfold realizes
  omega

theorem scan_table :
    ¬ realizes 0 ∧ ¬ realizes 1 ∧ realizes 2 ∧ ¬ realizes 3 ∧
    ¬ realizes 4 := by
  unfold realizes
  norm_num

end GppWWIFSignatureScan

#print axioms GppWWIFSignatureScan.only_22
#print axioms GppWWIFSignatureScan.scan_table
