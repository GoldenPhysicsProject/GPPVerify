/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# SU(3) Casimir values, finite exact form

Langlands joint (Daniel, 2026-12-28). Formula
`(p²+q²+pq+3p+3q)/3` stated; fundamental, adjoint, decuplet and
conjugation symmetry exact. Formula prose only.
-/

noncomputable section

namespace GppSU3Casimir

def casimir (p q : ℕ) : ℚ :=
  (p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q : ℚ) / 3

theorem fundamental : casimir 1 0 = 4 / 3 := by
  unfold casimir
  norm_num

theorem adjoint : casimir 1 1 = 3 := by
  unfold casimir
  norm_num

theorem decuplet : casimir 3 0 = 6 := by
  unfold casimir
  norm_num

theorem conjugation (p q : ℕ) : casimir p q = casimir q p := by
  unfold casimir
  congr 1
  push_cast
  ring

theorem control_no_pq :
    ((1 : ℚ) ^ 2 + 1 ^ 2 + 3 * 1 + 3 * 1) / 3 ≠ 3 := by
  norm_num

end GppSU3Casimir

end

#print axioms GppSU3Casimir.fundamental
#print axioms GppSU3Casimir.adjoint
#print axioms GppSU3Casimir.decuplet
#print axioms GppSU3Casimir.conjugation
#print axioms GppSU3Casimir.control_no_pq
