/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Spectral efficiency, finite exact cases

Langlands joint (Daniel, 2026-12-28). Efficiency form stated;
unit, halving and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppSpectralEfficiency

def eff (R B : ℝ) : ℝ := R / B

theorem unit (B : ℝ) (h : B ≠ 0) : eff B B = 1 := by
  unfold eff
  field_simp

theorem double_B (R B : ℝ) : eff R (2 * B) = eff R B / 2 := by
  unfold eff
  ring

theorem extract (R B : ℝ) (h : B ≠ 0) : eff R B * B = R := by
  unfold eff
  field_simp

end GppSpectralEfficiency

end

#print axioms GppSpectralEfficiency.unit
#print axioms GppSpectralEfficiency.double_B
#print axioms GppSpectralEfficiency.extract
