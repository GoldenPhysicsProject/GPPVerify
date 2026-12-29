/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Moseley law, finite square form

Dynamics joint (Daniel, 2026-12-28). Frequency form stated;
doubling, screening point and linear control exact. Screening
prose only.
-/

noncomputable section

namespace GppMoseley

def freq (a Z b : ℝ) : ℝ := a ^ 2 * (Z - b) ^ 2

theorem doubling (a Z b : ℝ) :
    freq a (b + 2 * (Z - b)) b = 4 * freq a Z b := by
  unfold freq
  ring

theorem screening_point (a b : ℝ) : freq a b b = 0 := by
  unfold freq
  ring

theorem control_linear : (2 : ℝ) / 1 ≠ 4 := by
  norm_num

end GppMoseley

end

#print axioms GppMoseley.doubling
#print axioms GppMoseley.screening_point
#print axioms GppMoseley.control_linear
