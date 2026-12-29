/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Detectivity, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Detectivity form stated;
unit, half and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppDetectivity

def dstar (C nep : ℝ) : ℝ := C / nep

theorem unit (C : ℝ) (h : C ≠ 0) : dstar C C = 1 := by
  unfold dstar
  exact div_self h

theorem half (C : ℝ) (h : C ≠ 0) : dstar C (2 * C) = 1 / 2 := by
  unfold dstar
  field_simp

theorem extract (C nep : ℝ) (h : nep ≠ 0) : dstar C nep * nep = C := by
  unfold dstar
  exact div_mul_cancel₀ C h

end GppDetectivity

end

#print axioms GppDetectivity.unit
#print axioms GppDetectivity.half
#print axioms GppDetectivity.extract
