/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Exterior-square Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only: `GL₄`
parameters `α, β, γ, δ` lift to the six pairwise products on `GL₆`.
Trace and determinant identities exact, temperedness forward, shifted
control gives three non-tempered products. Lift existence prose only.
-/

noncomputable section

namespace GppExteriorSquare

/-- **Trace identity:** sum of pairwise products. -/
theorem trace_identity (α β γ δ : ℂ) :
    α * β + α * γ + α * δ + β * γ + β * δ + γ * δ =
      ((α + β + γ + δ) ^ 2 - (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2)) / 2 := by
  ring

/-- **Determinant identity:** product of the six pairwise products. -/
theorem determinant_identity (α β γ δ : ℂ) :
    (α * β) * (α * γ) * (α * δ) * (β * γ) * (β * δ) * (γ * δ) =
      (α * β * γ * δ) ^ 3 := by
  ring

/-- **Temperedness preserved, forward only.** -/
theorem tempered_preserved {α β γ δ : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hδ : ‖δ‖ = 1) :
    ‖α * β‖ = 1 ∧ ‖α * γ‖ = 1 ∧ ‖α * δ‖ = 1 ∧
      ‖β * γ‖ = 1 ∧ ‖β * δ‖ = 1 ∧ ‖γ * δ‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [norm_mul, hα, hβ, hγ, hδ]

/-- **Shifted control:** one shifted parameter gives three
non-tempered pairwise products, each of norm `p^θ`. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ)
    {β γ δ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hδ : ‖δ‖ = 1) :
    ‖((p ^ θ : ℝ) : ℂ) * β‖ = p ^ θ ∧
      ‖((p ^ θ : ℝ) : ℂ) * γ‖ = p ^ θ ∧
      ‖((p ^ θ : ℝ) : ℂ) * δ‖ = p ^ θ ∧
      p ^ θ ≠ 1 := by
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖((p ^ θ : ℝ) : ℂ) * z‖ = p ^ θ := by
    intro z hz
    rw [norm_mul, hz, mul_one]
    simp [Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos (show (0:ℝ) < p by linarith) θ)]
  exact ⟨hnorm β hβ, hnorm γ hγ, hnorm δ hδ,
    ne_of_gt (Real.one_lt_rpow hp hθ)⟩

end GppExteriorSquare

end

#print axioms GppExteriorSquare.trace_identity
#print axioms GppExteriorSquare.determinant_identity
#print axioms GppExteriorSquare.tempered_preserved
#print axioms GppExteriorSquare.shifted_control
