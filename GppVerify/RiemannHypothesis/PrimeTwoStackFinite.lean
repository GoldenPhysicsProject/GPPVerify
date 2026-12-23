/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.NumberGravityStackFinite
import Mathlib.Tactic

/-!
# Prime two stack, finite layer

`s = Δ` regardless; mechanism layer. Prime 2 seam,
z=1 fixed point z↦z² uniquely. Finite form: seam map
fixed points.
-/

noncomputable section

namespace GppPrimeTwoStackFinite

/-- Seam map datum. -/
def seamMap (z : ℝ) : ℝ :=
  z ^ 2

theorem seamMap_fixed_iff {z : ℝ} :
    seamMap z = z ↔ z = 0 ∨ z = 1 := by
  unfold seamMap
  constructor
  · intro h
    have : z * (z - 1) = 0 := by
      have h2 : z ^ 2 - z = 0 := by linarith
      have : z * (z - 1) = z ^ 2 - z := by ring
      rw [this]
      exact h2
    rcases mul_eq_zero.mp this with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

end GppPrimeTwoStackFinite

end

#print axioms GppPrimeTwoStackFinite.seamMap_fixed_iff
