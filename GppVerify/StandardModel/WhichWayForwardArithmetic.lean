/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: X = 3(B-L) arithmetic

Appendix inventory (WWIF v32): the `X = 3(B-L)` parity/anomaly arithmetic
including charge-conjugation-even residual deck parity. One generation in
left-handed Weyl convention, with right-handed neutrino: charges
`Q_L : +1` (6 states), `u^c : -1` (3), `d^c : -1` (3), `L : -3` (2),
`e^c : +3` (1), `N^c : +3` (1). Every fermion charge is odd, the linear
and cubic anomaly sums vanish, and charge conjugation (negation) preserves
the parity of every charge: the residual deck parity is C-even.
-/

namespace GppWWIFArithmetic

/-- One generation, (multiplicity, X charge) pairs, LH Weyl convention. -/
def generation : List (ℕ × ℤ) :=
  [(6, 1), (3, -1), (3, -1), (2, -3), (1, 3), (1, 3)]

/-- Every fermion carries odd X: the Spin^c parity condition. -/
theorem all_charges_odd :
    ∀ p ∈ generation, Odd p.2 := by decide

/-- Linear anomaly cancels: `∑ mult * X = 0`. -/
theorem linear_anomaly_cancels :
    (generation.map fun p => (p.1 : ℤ) * p.2).sum = 0 := by decide

/-- Cubic anomaly cancels: `∑ mult * X^3 = 0`. -/
theorem cubic_anomaly_cancels :
    (generation.map fun p => (p.1 : ℤ) * p.2 ^ 3).sum = 0 := by decide

/-- Without the right-handed neutrino the sums do not cancel: `N^c` is
forced by the arithmetic. -/
theorem neutrino_forced :
    ((generation.dropLast).map fun p => (p.1 : ℤ) * p.2).sum ≠ 0 ∧
    ((generation.dropLast).map fun p => (p.1 : ℤ) * p.2 ^ 3).sum ≠ 0 := by
  decide

/-- Charge conjugation negates X and preserves its parity: the residual
deck parity `(-1)^X` is C-even. -/
theorem deck_parity_c_even (x : ℤ) : (-1 : ℤ) ^ (-x) = (-1 : ℤ) ^ x := by
  rcases neg_one_zpow_eq_or (𝕜 := ℤ) x with h | h <;> rw [zpow_neg, h] <;> norm_num

end GppWWIFArithmetic

#print axioms GppWWIFArithmetic.all_charges_odd
#print axioms GppWWIFArithmetic.linear_anomaly_cancels
#print axioms GppWWIFArithmetic.cubic_anomaly_cancels
#print axioms GppWWIFArithmetic.neutrino_forced
#print axioms GppWWIFArithmetic.deck_parity_c_even
