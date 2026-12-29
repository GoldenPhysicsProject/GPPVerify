/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Breit-Wigner resonance, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form
`σ(E) = σ₀(Γ²/4)/((E-E₀)²+Γ²/4)` stated: peak, half maximum,
symmetry, zero-width control. Derivation prose only.
-/

noncomputable section

namespace GppBreitWigner

def sigma (σ0 E E0 Γ : ℝ) : ℝ :=
  σ0 * (Γ ^ 2 / 4) / ((E - E0) ^ 2 + Γ ^ 2 / 4)

theorem peak {σ0 E0 Γ : ℝ} (hΓ : Γ ≠ 0) :
    sigma σ0 E0 E0 Γ = σ0 := by
  unfold sigma
  field_simp
  ring

theorem half_max {σ0 E0 Γ : ℝ} (hΓ : Γ ≠ 0) :
    sigma σ0 (E0 + Γ / 2) E0 Γ = σ0 / 2 := by
  unfold sigma
  field_simp
  ring

theorem symmetry (σ0 x E0 Γ : ℝ) :
    sigma σ0 (E0 + x) E0 Γ = sigma σ0 (E0 - x) E0 Γ := by
  unfold sigma
  congr 2 <;> ring

theorem control_zero_width {σ0 E E0 : ℝ} (h : E ≠ E0) :
    sigma σ0 E E0 0 = 0 := by
  unfold sigma
  simp

end GppBreitWigner

end

#print axioms GppBreitWigner.peak
#print axioms GppBreitWigner.half_max
#print axioms GppBreitWigner.symmetry
#print axioms GppBreitWigner.control_zero_width
