/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Asai parameters, conjugate structure

Langlands joint (Daniel, 2026-12-28). Distinct conjugate version:
`(α, β)` with conjugate pair `(conj α, conj β)` gives Asai parameters
`α conj α, α conj β, β conj α, β conj β`; trace `|α + β|²` real
nonnegative, determinant `(normSq (αβ))²`, temperedness forward, shifted
control. Lift prose only.
-/

noncomputable section

namespace GppAsai

theorem trace_identity (α β : ℂ) :
    α * (starRingEnd ℂ α) + α * (starRingEnd ℂ β) +
        β * (starRingEnd ℂ α) + β * (starRingEnd ℂ β) =
      ((Complex.normSq (α + β) : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp [map_add]
  ring

theorem trace_nonneg (α β : ℂ) :
    0 ≤ Complex.normSq (α + β) :=
  Complex.normSq_nonneg _

theorem determinant_identity (α β : ℂ) :
    (α * (starRingEnd ℂ α)) * (α * (starRingEnd ℂ β)) *
        (β * (starRingEnd ℂ α)) * (β * (starRingEnd ℂ β)) =
      ((Complex.normSq (α * β) : ℝ) : ℂ) ^ 2 := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp [map_mul]
  ring

theorem tempered_preserved {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    ‖α * (starRingEnd ℂ α)‖ = 1 ∧ ‖α * (starRingEnd ℂ β)‖ = 1 ∧
      ‖β * (starRingEnd ℂ α)‖ = 1 ∧ ‖β * (starRingEnd ℂ β)‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [norm_mul, Complex.norm_conj, hα, hβ]

/-- **Shifted control:** `α = p^θ` real, `β` unit: the mixed product
shown has norm `p^θ`. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ)
    {β : ℂ} (hβ : ‖β‖ = 1) :
    ‖(((p ^ θ : ℝ) : ℂ)) * (starRingEnd ℂ β)‖ = p ^ θ ∧
      p ^ θ ≠ 1 := by
  constructor
  · rw [norm_mul, Complex.norm_conj, hβ, mul_one]
    simp [Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos (show (0:ℝ) < p by linarith) θ)]
  · exact ne_of_gt (Real.one_lt_rpow hp hθ)

end GppAsai

end

#print axioms GppAsai.trace_identity
#print axioms GppAsai.trace_nonneg
#print axioms GppAsai.determinant_identity
#print axioms GppAsai.tempered_preserved
#print axioms GppAsai.shifted_control
