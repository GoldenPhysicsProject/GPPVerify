/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Weyl dimension formula for SU(3), finite values

Langlands joint (Daniel, 2026-12-28). Formula
`(p+1)(q+1)(p+q+2)/2` stated; fundamental, adjoint, decuplet and
conjugation symmetry exact. Formula prose only.
-/

noncomputable section

namespace GppWeylDimension

def dimSU3 (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2

theorem fundamental : dimSU3 1 0 = 3 := by
  unfold dimSU3
  norm_num

theorem adjoint : dimSU3 1 1 = 8 := by
  unfold dimSU3
  norm_num

theorem decuplet : dimSU3 3 0 = 10 := by
  unfold dimSU3
  norm_num

theorem conjugation (p q : ℕ) : dimSU3 p q = dimSU3 q p := by
  unfold dimSU3
  congr 1
  ring

theorem control_no_half : (1 + 1) * (1 + 1) * (1 + 1 + 2) ≠ 8 := by
  norm_num

end GppWeylDimension

end

#print axioms GppWeylDimension.fundamental
#print axioms GppWeylDimension.adjoint
#print axioms GppWeylDimension.decuplet
#print axioms GppWeylDimension.conjugation
#print axioms GppWeylDimension.control_no_half
