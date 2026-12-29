/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Dispersion parameter, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Parameter form stated;
zero, quadrupling and sign cases exact. Optics prose only.
-/

noncomputable section

namespace GppDispersionParameter

def param (lam c g : ℝ) : ℝ := -(lam ^ 2 / c) * g

theorem zero (lam c : ℝ) : param lam c 0 = 0 := by
  unfold param
  ring

theorem double_lam (lam c g : ℝ) : param (2 * lam) c g = 4 * param lam c g := by
  unfold param
  ring

theorem sign (lam c g : ℝ) : param lam c (-g) = -param lam c g := by
  unfold param
  ring

end GppDispersionParameter

end

#print axioms GppDispersionParameter.zero
#print axioms GppDispersionParameter.double_lam
#print axioms GppDispersionParameter.sign
