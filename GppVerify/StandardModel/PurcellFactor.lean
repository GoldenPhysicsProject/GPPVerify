/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Purcell factor, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Factor form stated constant absorbed;
equal, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppPurcellFactor

def factor (C Q V : ℝ) : ℝ := C * Q / V

theorem equal (C V : ℝ) (h : V ≠ 0) : factor C V V = C := by
  unfold factor
  field_simp

theorem double_V (C Q V : ℝ) : factor C Q (2 * V) = factor C Q V / 2 := by
  unfold factor
  ring

theorem extract (C Q V : ℝ) (h : V ≠ 0) : factor C Q V * V = C * Q := by
  unfold factor
  exact div_mul_cancel₀ (C * Q) h

end GppPurcellFactor

end

#print axioms GppPurcellFactor.equal
#print axioms GppPurcellFactor.double_V
#print axioms GppPurcellFactor.extract
