/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.NumberTheory.GL2SatakeFinite
import Mathlib.Tactic

/-!
# Rankin–Selberg tensor product Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only: `GL₂ ×
GL₂` Satake parameters `(α, β)`, `(γ, δ)` lift to the four `GL₄`
parameters `αγ, αδ, βγ, βδ`. Trace, determinant, and Euler denominator
identities are exact; temperedness is preserved in the forward
direction only (unit products do not force each factor unit). The
shifted control `α = p^θ`, `β = p^{-θ}` shows the exponent adds.
Automorphic existence of the lift is prose only, the next joint.
-/

noncomputable section

namespace GppRankinSelberg

/-- **Trace identity:** `(α + β)(γ + δ)` is the sum of the four
tensor-product parameters. -/
theorem trace_product (α β γ δ : ℂ) :
    (α + β) * (γ + δ) = α * γ + α * δ + β * γ + β * δ := by ring

/-- **Determinant identity:** the product of the four parameters is
`(αβ)² (γδ)²`. -/
theorem determinant_product (α β γ δ : ℂ) :
    (α * γ) * (α * δ) * (β * γ) * (β * δ) = (α * β) ^ 2 * (γ * δ) ^ 2 := by
  ring

/-- **Euler denominator factorization** into the four linear factors. -/
theorem euler_factorization (α β γ δ X : ℂ) :
    (1 - α * γ * X) * (1 - α * δ * X) * (1 - β * γ * X) *
        (1 - β * δ * X) =
      1 - (α + β) * (γ + δ) * X +
        (α * β * (γ ^ 2 + δ ^ 2) + γ * δ * (α ^ 2 + β ^ 2) +
          2 * α * β * γ * δ) * X ^ 2 -
        (α + β) * (γ + δ) * (α * β) * (γ * δ) * X ^ 3 +
        (α * β) ^ 2 * (γ * δ) ^ 2 * X ^ 4 := by
  ring

/-- **Temperedness preserved, forward only:** unit parameters lift to
unit parameters. -/
theorem tempered_preserved {α β γ δ : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hδ : ‖δ‖ = 1) :
    ‖α * γ‖ = 1 ∧ ‖α * δ‖ = 1 ∧ ‖β * γ‖ = 1 ∧ ‖β * δ‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [norm_mul, hα, hβ, hγ, hδ]

/-- **Shifted control:** a shifted parameter `α = p^θ` with `θ > 0`,
`p > 1` lifts to a non-tempered parameter against any unit `γ`; the
exponent adds. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ)
    {γ : ℂ} (hγ : ‖γ‖ = 1) :
    ‖((p ^ θ : ℝ) : ℂ) * γ‖ ≠ 1 := by
  rw [norm_mul, hγ, mul_one]
  have h1 : (1:ℝ) < p ^ θ := Real.one_lt_rpow hp hθ
  simp [Complex.norm_real, abs_of_pos (by linarith : (0:ℝ) < p ^ θ)]
  exact ne_of_gt h1

/-- **Delta arithmetic check:** `a₂² = 576` for `a₂ = -24`, the
tensor trace value by `trace_product`. Bare arithmetic. -/
theorem delta_delta_trace : (-24 : ℂ) * (-24) = 576 := by norm_num

end GppRankinSelberg

end

#print axioms GppRankinSelberg.trace_product
#print axioms GppRankinSelberg.euler_factorization
#print axioms GppRankinSelberg.tempered_preserved
#print axioms GppRankinSelberg.shifted_control
#print axioms GppRankinSelberg.determinant_product
#print axioms GppRankinSelberg.delta_delta_trace
