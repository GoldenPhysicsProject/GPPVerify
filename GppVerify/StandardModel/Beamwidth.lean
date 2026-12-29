/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Beamwidth, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Width form stated with
constant absorbed; unit, half and extraction cases exact.
Optics prose only.
-/

noncomputable section

namespace GppBeamwidth

def width (C lam D : ℝ) : ℝ := C * lam / D

theorem unit (C lam : ℝ) (h : lam ≠ 0) : width C lam lam = C := by
  unfold width
  field_simp

theorem half (C lam : ℝ) (h : lam ≠ 0) : width C lam (2 * lam) = C / 2 := by
  unfold width
  field_simp
  ring

theorem extract (C lam D : ℝ) (h : D ≠ 0) : width C lam D * D = C * lam := by
  unfold width
  exact div_mul_cancel₀ (C * lam) h

end GppBeamwidth

end

#print axioms GppBeamwidth.unit
#print axioms GppBeamwidth.half
#print axioms GppBeamwidth.extract
