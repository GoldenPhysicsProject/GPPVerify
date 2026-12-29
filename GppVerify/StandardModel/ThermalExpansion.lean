/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Thermal expansion, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Expansion form stated;
doubling, zero and extraction cases exact. Materials prose only.
-/

noncomputable section

namespace GppThermalExpansion

def deltaL (alpha L deltaT : ℝ) : ℝ := alpha * L * deltaT

theorem double_deltaT (alpha L deltaT : ℝ) :
    deltaL alpha L (2 * deltaT) = 2 * deltaL alpha L deltaT := by
  unfold deltaL
  ring

theorem deltaT_zero (alpha L : ℝ) : deltaL alpha L 0 = 0 := by
  unfold deltaL
  ring

theorem extract (alpha L deltaT : ℝ) (hL : L ≠ 0) (hT : deltaT ≠ 0) :
    deltaL alpha L deltaT / (L * deltaT) = alpha := by
  unfold deltaL
  field_simp
  ring

end GppThermalExpansion

end

#print axioms GppThermalExpansion.double_deltaT
#print axioms GppThermalExpansion.deltaT_zero
#print axioms GppThermalExpansion.extract
