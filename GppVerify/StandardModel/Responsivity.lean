/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Responsivity, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Responsivity form stated;
zero and doubling cases exact. Optics prose only.
-/

noncomputable section

namespace GppResponsivity

def resp (C qe lam : ℝ) : ℝ := C * qe * lam

theorem qe_zero (C lam : ℝ) : resp C 0 lam = 0 := by
  unfold resp
  ring

theorem lam_zero (C qe : ℝ) : resp C qe 0 = 0 := by
  unfold resp
  ring

theorem double_lam (C qe lam : ℝ) : resp C qe (2 * lam) = 2 * resp C qe lam := by
  unfold resp
  ring

end GppResponsivity

end

#print axioms GppResponsivity.qe_zero
#print axioms GppResponsivity.lam_zero
#print axioms GppResponsivity.double_lam
