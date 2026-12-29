/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Boltzmann ratio, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Ratio form stated in terms
of the exponential factor; two values and squaring exact.
Statistical prose only.
-/

noncomputable section

namespace GppBoltzmannRatio

def ratio (e : ℝ) : ℝ := e

theorem e_half : ratio (1 / 2) = 1 / 2 := by
  unfold ratio
  rfl

theorem e_one : ratio 1 = 1 := by
  unfold ratio
  rfl

theorem square (e : ℝ) : ratio (e ^ 2) = (ratio e) ^ 2 := by
  unfold ratio
  rfl

end GppBoltzmannRatio

end

#print axioms GppBoltzmannRatio.e_half
#print axioms GppBoltzmannRatio.e_one
#print axioms GppBoltzmannRatio.square
