/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Schottky anomaly, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Heat-capacity form stated;
equal-weight, zero-gap and doubling cases exact.
Statistical prose only.
-/

noncomputable section

namespace GppSchottkyAnomaly

def heatCap (x e : ℝ) : ℝ := x ^ 2 * e / (1 + e) ^ 2

theorem e_one (x : ℝ) : heatCap x 1 = x ^ 2 / 4 := by
  unfold heatCap
  ring

theorem x_zero (e : ℝ) : heatCap 0 e = 0 := by
  unfold heatCap
  simp

theorem double_x (x e : ℝ) : heatCap (2 * x) e = 4 * heatCap x e := by
  unfold heatCap
  ring

end GppSchottkyAnomaly

end

#print axioms GppSchottkyAnomaly.e_one
#print axioms GppSchottkyAnomaly.x_zero
#print axioms GppSchottkyAnomaly.double_x
