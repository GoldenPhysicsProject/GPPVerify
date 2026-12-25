/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Finite autocorrelation: positive-definite, yet a twin lag can vanish

The cyclic autocorrelation `c(h) = Σ_n a(n) a(n+h)` of a function on `ZMod N` is positive-definite
(`cacorr_posdef`, `cacorr_posdef_nonneg`).  The integer example `a = 1_{0,1}` on `ZMod 4` has
`c(0) = 2` and `c(2) = 0` (`a4_c0`, `a4_c2`).

## Scope, stated exactly

This kills one naive implication, **generic positive-definiteness does not force a twin lag to be
nonzero**.  It says nothing about the Weil form, which encodes the zeros and is not generic
positive-definite data, and nothing about prime twins.
-/

namespace GppFiniteAutocorrelation

/-- Cyclic autocorrelation on `ZMod N`. -/
def cacorr {R : Type*} [CommSemiring R] {N : ℕ} [NeZero N] (a : ZMod N → R) (h : ZMod N) : R :=
  ∑ n, a n * a (n + h)

/-- Positive-definiteness: `Σ_{h,h'} z_h z_{h'} c(h' − h) = Σ_n (Σ_h z_h a(n+h))² ≥ 0`. -/
theorem cacorr_posdef {N : ℕ} [NeZero N] (a z : ZMod N → ℝ) :
    ∑ h, ∑ h', z h * z h' * cacorr a (h' - h) = ∑ n, (∑ h, z h * a (n + h)) ^ 2 := by
  have shift : ∀ h h' : ZMod N, cacorr a (h' - h) = ∑ m, a (m + h) * a (m + h') := by
    intro h h'
    unfold cacorr
    refine Fintype.sum_equiv (Equiv.subRight h) _ _ (fun n => ?_)
    simp only [Equiv.subRight_apply]
    rw [show n - h + h = n by ring, show n - h + h' = n + (h' - h) by ring]
  calc ∑ h, ∑ h', z h * z h' * cacorr a (h' - h)
      = ∑ h, ∑ h', ∑ m, z h * z h' * (a (m + h) * a (m + h')) := by
        simp_rw [shift, Finset.mul_sum]
    _ = ∑ h, ∑ m, ∑ h', z h * z h' * (a (m + h) * a (m + h')) :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ m, ∑ h, ∑ h', z h * z h' * (a (m + h) * a (m + h')) := Finset.sum_comm
    _ = ∑ n, (∑ h, z h * a (n + h)) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        ring

theorem cacorr_posdef_nonneg {N : ℕ} [NeZero N] (a z : ZMod N → ℝ) :
    0 ≤ ∑ h, ∑ h', z h * z h' * cacorr a (h' - h) := by
  rw [cacorr_posdef]
  exact Finset.sum_nonneg fun n _ => sq_nonneg _

/-- `ZMod 4`: `a = 1_{0,1}` (integer-valued, so kernel `decide` applies). -/
def a4 : ZMod 4 → ℤ := fun n => if n = 0 ∨ n = 1 then 1 else 0

theorem a4_c0 : cacorr a4 0 = 2 := by decide +kernel

theorem a4_c2 : cacorr a4 2 = 0 := by decide +kernel


#print axioms cacorr_posdef
#print axioms cacorr_posdef_nonneg
#print axioms a4_c0
#print axioms a4_c2

end GppFiniteAutocorrelation
