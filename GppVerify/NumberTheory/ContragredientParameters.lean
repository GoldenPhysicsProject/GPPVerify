/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Contragredient Satake parameters

Langlands joint (Daniel, 2026-12-28). Parameter algebra only:
`(α, β) → (α⁻¹, β⁻¹)`, trace and determinant identities, temperedness
iff inverse unit (genuine iff here), shifted exponent sign flip.
Self-dual parameter-set condition is prose only.
-/

noncomputable section

namespace GppContragredient

theorem trace_identity {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    α⁻¹ + β⁻¹ = (α + β) / (α * β) := by
  field_simp
  ring

theorem determinant_identity {α β : ℂ} :
    α⁻¹ * β⁻¹ = (α * β)⁻¹ := by
  rw [mul_inv]

/-- **Temperedness iff:** unit iff inverse unit, genuine iff. -/
theorem tempered_iff {α : ℂ} (_hα : α ≠ 0) :
    ‖α⁻¹‖ = 1 ↔ ‖α‖ = 1 := by
  rw [norm_inv]
  constructor
  · intro h
    have : ‖α‖⁻¹ = 1 := h
    exact inv_eq_one.mp this
  · intro h
    rw [h]
    simp

/-- **Shifted control:** inverse norm `p^{-θ}`, exponent flips sign. -/
theorem shifted_control {p θ : ℝ} (hp : 1 < p) (hθ : 0 < θ) :
    ‖(((p ^ θ : ℝ) : ℂ))⁻¹‖ = p ^ (-θ) ∧ p ^ (-θ) ≠ 1 := by
  constructor
  · rw [norm_inv]
    simp [Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos (show (0:ℝ) < p by linarith) θ),
      Real.rpow_neg (show (0:ℝ) ≤ p by linarith)]
  · have h : p ^ (-θ) < 1 := by
      rw [Real.rpow_neg (show (0:ℝ) ≤ p by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp hθ)
    exact ne_of_lt h

end GppContragredient

end

#print axioms GppContragredient.trace_identity
#print axioms GppContragredient.determinant_identity
#print axioms GppContragredient.tempered_iff
#print axioms GppContragredient.shifted_control
