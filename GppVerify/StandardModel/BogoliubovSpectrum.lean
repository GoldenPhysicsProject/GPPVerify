/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Bogoliubov spectrum, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `E = √(ε² + Δ²)` stated:
gap lower bound, Fermi-point value, squared identity, gapless
control. Microscopic derivation prose only.
-/

noncomputable section

namespace GppBogoliubov

def energy (ε Δ : ℝ) : ℝ := Real.sqrt (ε ^ 2 + Δ ^ 2)

theorem gap_le (ε Δ : ℝ) : |Δ| ≤ energy ε Δ := by
  unfold energy
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ε]

theorem at_zero (Δ : ℝ) : energy 0 Δ = |Δ| := by
  unfold energy
  simp [Real.sqrt_sq_eq_abs]

theorem sq_identity (ε Δ : ℝ) :
    energy ε Δ ^ 2 - ε ^ 2 = Δ ^ 2 := by
  unfold energy
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem control_gapless (ε : ℝ) : energy ε 0 = |ε| := by
  unfold energy
  simp [Real.sqrt_sq_eq_abs]

end GppBogoliubov

end

#print axioms GppBogoliubov.gap_le
#print axioms GppBogoliubov.at_zero
#print axioms GppBogoliubov.sq_identity
#print axioms GppBogoliubov.control_gapless
