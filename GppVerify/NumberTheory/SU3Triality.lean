/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# SU(3) triality, finite center charges

Langlands joint (Daniel, 2026-12-28). Charge `(p-q) mod 3` stated
in integer form; fundamental, antifundamental, adjoint, decuplet
and additivity exact. Center prose only.
-/

noncomputable section

namespace GppSU3Triality

def charge (p q : ℤ) : ℤ := (p - q) % 3

theorem fundamental : charge 1 0 = 1 := by
  unfold charge
  norm_num

theorem antifundamental : charge 0 1 = 2 := by
  unfold charge
  norm_num

theorem adjoint : charge 1 1 = 0 := by
  unfold charge
  norm_num

theorem decuplet : charge 3 0 = 0 := by
  unfold charge
  norm_num

theorem additivity (p q r s : ℤ) :
    charge (p + r) (q + s) = (charge p q + charge r s) % 3 := by
  unfold charge
  have h : p + r - (q + s) = (p - q) + (r - s) := by ring
  rw [h, Int.add_emod]

theorem control_plus : (1 + 1 : ℤ) % 3 ≠ 0 := by
  norm_num

end GppSU3Triality

end

#print axioms GppSU3Triality.fundamental
#print axioms GppSU3Triality.antifundamental
#print axioms GppSU3Triality.adjoint
#print axioms GppSU3Triality.decuplet
#print axioms GppSU3Triality.additivity
#print axioms GppSU3Triality.control_plus
