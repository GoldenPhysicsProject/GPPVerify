/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Rod wave speed, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Squared speed form stated;
scaling and extraction cases exact. Materials prose only.
-/

noncomputable section

namespace GppRodWaveSpeed

def speedSq (E rho : ℝ) : ℝ := E / rho

theorem quad_E (E rho : ℝ) : speedSq (4 * E) rho = 4 * speedSq E rho := by
  unfold speedSq
  ring

theorem quad_rho (E rho : ℝ) : speedSq E (4 * rho) = speedSq E rho / 4 := by
  unfold speedSq
  ring

theorem extract (E rho : ℝ) (h : rho ≠ 0) : speedSq E rho * rho = E := by
  unfold speedSq
  field_simp

end GppRodWaveSpeed

end

#print axioms GppRodWaveSpeed.quad_E
#print axioms GppRodWaveSpeed.quad_rho
#print axioms GppRodWaveSpeed.extract
