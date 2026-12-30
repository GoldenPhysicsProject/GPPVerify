/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Character-twist Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only:
`(α, β) → (χα, χβ)`, trace/determinant scaling, temperedness iff
`|χ| = 1` given unit `α`, quadratic sign, shifted scaling.
Automorphic twist prose only.
-/

noncomputable section

namespace GppTwist

theorem trace_scales (χ α β : ℂ) :
    χ * α + χ * β = χ * (α + β) := by ring

theorem determinant_scales (χ α β : ℂ) :
    (χ * α) * (χ * β) = χ ^ 2 * (α * β) := by ring

/-- **Temperedness iff** given unit `α`. -/
theorem tempered_iff {χ α : ℂ} (hα : ‖α‖ = 1) :
    ‖χ * α‖ = 1 ↔ ‖χ‖ = 1 := by
  rw [norm_mul, hα, mul_one]

theorem quadratic_sign (α β : ℂ) :
    (-1 : ℂ) * α + (-1 : ℂ) * β = -(α + β) := by ring

/-- **Shifted control:** norms scale by `p^θ`. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ)
    {α : ℂ} (hα : ‖α‖ = 1) :
    ‖(((p ^ θ : ℝ) : ℂ)) * α‖ = p ^ θ ∧ p ^ θ ≠ 1 := by
  constructor
  · rw [norm_mul, hα, mul_one]
    simp [Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos (show (0:ℝ) < p by linarith) θ)]
  · exact ne_of_gt (Real.one_lt_rpow hp hθ)

end GppTwist

end

#print axioms GppTwist.trace_scales
#print axioms GppTwist.determinant_scales
#print axioms GppTwist.tempered_iff
#print axioms GppTwist.quadratic_sign
#print axioms GppTwist.shifted_control
