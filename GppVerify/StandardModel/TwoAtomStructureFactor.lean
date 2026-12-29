/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Two-atom structure factor, finite intensity values

Dynamics joint (Daniel, 2026-12-28). Intensity form stated;
constructive, destructive, quadrature and bound exact. Scattering
prose only.
-/

noncomputable section

namespace GppStructureFactor

def intensity (f c : ℝ) : ℝ := 2 * f ^ 2 * (1 + c)

theorem constructive (f : ℝ) : intensity f 1 = 4 * f ^ 2 := by
  unfold intensity
  ring

theorem destructive (f : ℝ) : intensity f (-1) = 0 := by
  unfold intensity
  ring

theorem quadrature (f : ℝ) : intensity f 0 = 2 * f ^ 2 := by
  unfold intensity
  ring

theorem bound {f c : ℝ} (hc : c ≤ 1) :
    intensity f c ≤ 4 * f ^ 2 := by
  unfold intensity
  nlinarith [sq_nonneg f]

end GppStructureFactor

end

#print axioms GppStructureFactor.constructive
#print axioms GppStructureFactor.destructive
#print axioms GppStructureFactor.quadrature
#print axioms GppStructureFactor.bound
