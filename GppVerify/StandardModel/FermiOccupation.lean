/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fermi occupation, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Occupation form stated in
terms of the exponential factor; two values and extraction exact.
Statistical prose only.
-/

noncomputable section

namespace GppFermiOccupation

def occupation (e : ℝ) : ℝ := 1 / (e + 1)

theorem e_one : occupation 1 = 1 / 2 := by
  unfold occupation
  norm_num

theorem e_three : occupation 3 = 1 / 4 := by
  unfold occupation
  norm_num

theorem extraction (e : ℝ) (he : e + 1 ≠ 0) :
    1 / occupation e - 1 = e := by
  unfold occupation
  field_simp
  ring

end GppFermiOccupation

end

#print axioms GppFermiOccupation.e_one
#print axioms GppFermiOccupation.e_three
#print axioms GppFermiOccupation.extraction
