/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Johnson noise, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Variance form stated;
zero, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppJohnsonNoise

def variance (C T R : ℝ) : ℝ := C * T * R

theorem zero (C R : ℝ) : variance C 0 R = 0 := by
  unfold variance
  ring

theorem double_R (C T R : ℝ) : variance C T (2 * R) = 2 * variance C T R := by
  unfold variance
  ring

theorem extract (C T R : ℝ) : variance C T R = C * T * R := rfl

end GppJohnsonNoise

end

#print axioms GppJohnsonNoise.zero
#print axioms GppJohnsonNoise.double_R
#print axioms GppJohnsonNoise.extract
