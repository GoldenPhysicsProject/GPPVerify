/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Free-space loss, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Loss form stated with
constant absorbed; unit, double and control cases exact.
Optics prose only.
-/

noncomputable section

namespace GppFreeSpaceLoss

def loss (C d lam : ℝ) : ℝ := C * (d / lam) ^ 2

theorem unit (C lam : ℝ) (h : lam ≠ 0) : loss C lam lam = C := by
  unfold loss
  field_simp

theorem double (C lam : ℝ) (h : lam ≠ 0) : loss C (2 * lam) lam = 4 * C := by
  unfold loss
  field_simp
  ring

theorem control (d lam : ℝ) : loss 0 d lam = 0 := by
  unfold loss
  ring

end GppFreeSpaceLoss

end

#print axioms GppFreeSpaceLoss.unit
#print axioms GppFreeSpaceLoss.double
#print axioms GppFreeSpaceLoss.control
