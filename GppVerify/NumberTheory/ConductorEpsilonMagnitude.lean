/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Conductor epsilon magnitude, finite form

Langlands joint (Daniel, 2026-12-28). Magnitude hypothesis
`N^(1/2 - σ)` stated: centre value `1`, endpoints `√N` and `1/√N`,
reciprocal pair product `1`. Local epsilon existence prose only.
-/

noncomputable section

namespace GppConductor

/-- Epsilon magnitude at real part `σ`. -/
def magnitude (N σ : ℝ) : ℝ := N ^ (1/2 - σ)

theorem centre {N : ℝ} (hN : 0 < N) : magnitude N (1/2) = 1 := by
  unfold magnitude
  simp

theorem at_zero {N : ℝ} (hN : 0 ≤ N) :
    magnitude N 0 = Real.sqrt N := by
  unfold magnitude
  rw [show (1/2 : ℝ) - 0 = 1/2 by norm_num, Real.sqrt_eq_rpow]

theorem at_one {N : ℝ} (hN : 0 < N) :
    magnitude N 1 = 1 / Real.sqrt N := by
  unfold magnitude
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num,
    Real.rpow_neg hN.le, Real.sqrt_eq_rpow, inv_eq_one_div]

theorem reciprocal_pair {N σ : ℝ} (hN : 0 < N) :
    magnitude N σ * magnitude N (1 - σ) = 1 := by
  unfold magnitude
  rw [← Real.rpow_add hN, show (1/2 - σ) + (1/2 - (1 - σ)) = (0 : ℝ) by ring]
  simp

end GppConductor

end

#print axioms GppConductor.centre
#print axioms GppConductor.at_zero
#print axioms GppConductor.at_one
#print axioms GppConductor.reciprocal_pair
