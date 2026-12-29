/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Shahidi gamma multiplicativity, finite form

Langlands joint (Daniel, 2026-12-28). Multiplicativity hypothesis
for gamma factors of a direct sum stated as definition: norm
multiplies, cocycle multiplies, centre unit preserved. Local
Shahidi theory prose only.
-/

noncomputable section

namespace GppShahidi

/-- Gamma factor of direct sum, multiplicativity definition. -/
def gammaSum (γ₁ γ₂ : ℂ) : ℂ := γ₁ * γ₂

theorem norm_gammaSum (γ₁ γ₂ : ℂ) :
    ‖gammaSum γ₁ γ₂‖ = ‖γ₁‖ * ‖γ₂‖ := by
  unfold gammaSum
  exact norm_mul γ₁ γ₂

theorem centre_unit {γ₁ γ₂ : ℂ}
    (h₁ : ‖γ₁‖ = 1) (h₂ : ‖γ₂‖ = 1) :
    ‖gammaSum γ₁ γ₂‖ = 1 := by
  rw [norm_gammaSum, h₁, h₂, mul_one]

/-- Cocycle: if each factor satisfies `γ(s)γ(1-s)=1` in values
`a,a'` and `b,b'`, the product does. -/
theorem cocycle {a a' b b' : ℂ}
    (ha : a * a' = 1) (hb : b * b' = 1) :
    gammaSum a b * gammaSum a' b' = 1 := by
  unfold gammaSum
  calc a * b * (a' * b') = (a * a') * (b * b') := by ring
    _ = 1 := by rw [ha, hb, mul_one]

end GppShahidi

end

#print axioms GppShahidi.norm_gammaSum
#print axioms GppShahidi.centre_unit
#print axioms GppShahidi.cocycle
