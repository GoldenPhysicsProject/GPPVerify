/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# V-number squared, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Squared form stated constant absorbed;
equal, quadrupling and zero cases exact. Optics prose only.
-/

noncomputable section

namespace GppVNumber

def squared (C a lam : ℝ) : ℝ := C * (a / lam) ^ 2

theorem equal (C lam : ℝ) (h : lam ≠ 0) : squared C lam lam = C := by
  unfold squared
  field_simp

theorem double_a (C a lam : ℝ) : squared C (2 * a) lam = 4 * squared C a lam := by
  unfold squared
  ring

theorem zero (C lam : ℝ) : squared C 0 lam = 0 := by
  unfold squared
  ring

end GppVNumber

end

#print axioms GppVNumber.equal
#print axioms GppVNumber.double_a
#print axioms GppVNumber.zero
