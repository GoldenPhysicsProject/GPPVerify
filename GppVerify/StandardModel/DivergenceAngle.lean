/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Divergence angle, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Angle form stated constant absorbed;
equal, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppDivergenceAngle

def angle (C lam w0 : ℝ) : ℝ := C * lam / w0

theorem equal (C w0 : ℝ) (h : w0 ≠ 0) : angle C w0 w0 = C := by
  unfold angle
  field_simp

theorem double_w0 (C lam w0 : ℝ) : angle C lam (2 * w0) = angle C lam w0 / 2 := by
  unfold angle
  ring

theorem extract (C lam w0 : ℝ) (h : w0 ≠ 0) : angle C lam w0 * w0 = C * lam := by
  unfold angle
  field_simp

end GppDivergenceAngle

end

#print axioms GppDivergenceAngle.equal
#print axioms GppDivergenceAngle.double_w0
#print axioms GppDivergenceAngle.extract
