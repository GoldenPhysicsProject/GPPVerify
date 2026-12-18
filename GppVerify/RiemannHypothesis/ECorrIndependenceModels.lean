/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Independence countermodels, finite layer

Flip model: a sign character at one prime is unitary and
multiplicative and breaks diagonal compatibility. Twist model:
shifting `Δ` by `iτ` preserves shadow pairing and moves the
vacuum anchor unless `τ = 0`. Finite algebraic layer only.
-/

namespace GppECorrIndependence

/-- Flip character on exponents of two: `(-1)^n`. -/
noncomputable def flipChar (n : ℤ) : ℝ := (-1) ^ n

theorem flipChar_mul (m n : ℤ) :
    flipChar (m + n) = flipChar m * flipChar n := by
  simp [flipChar, zpow_add₀]

theorem flipChar_unitary (n : ℤ) : |flipChar n| = 1 := by
  simp [flipChar]

theorem flipChar_one : flipChar 1 = -1 := by
  simp [flipChar]

theorem flip_breaks_diagonal : flipChar 1 ≠ 1 := by
  rw [flipChar_one]
  norm_num

/-- Twist shift of the spectral parameter. -/
def twist (τ : ℝ) (Δ : ℂ) : ℂ := Δ + τ * Complex.I

theorem twist_shadow (τ : ℝ) (Δ : ℂ) :
    twist τ (1 - Δ) = 1 - twist (-τ) Δ := by
  simp [twist]
  ring

theorem twist_moves_vacuum {τ : ℝ} (hτ : τ ≠ 0) :
    twist τ 0 ≠ 0 := by
  simp [twist, hτ]

theorem twist_anchor_forces (τ : ℝ) (h : twist τ 0 = 0) :
    τ = 0 := by
  by_contra hτ
  exact twist_moves_vacuum hτ h

end GppECorrIndependence

#print axioms GppECorrIndependence.flipChar_mul
#print axioms GppECorrIndependence.flip_breaks_diagonal
#print axioms GppECorrIndependence.twist_shadow
#print axioms GppECorrIndependence.twist_anchor_forces
