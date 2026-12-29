/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fermi golden rule, finite exact form

Dynamics joint (Daniel, 2026-12-28). Rate form
`Γ = (2π/ħ) M²ρ` stated: doubling, zero density, lifetime,
zero matrix element control. Derivation prose only.
-/

noncomputable section

namespace GppFermi

def rate (hbar M ρ : ℝ) : ℝ := (2 * Real.pi / hbar) * M ^ 2 * ρ

theorem doubling_matrix (hbar M ρ : ℝ) :
    rate hbar (2 * M) ρ = 4 * rate hbar M ρ := by
  unfold rate
  ring

theorem zero_density (hbar M : ℝ) : rate hbar M 0 = 0 := by
  unfold rate
  simp

theorem lifetime {hbar M ρ : ℝ} (hh : hbar ≠ 0) (hM : M ≠ 0)
    (hρ : ρ ≠ 0) :
    1 / rate hbar M ρ = hbar / (2 * Real.pi * M ^ 2 * ρ) := by
  unfold rate
  field_simp
  ring

theorem control_zero_matrix (hbar ρ : ℝ) : rate hbar 0 ρ = 0 := by
  unfold rate
  simp

end GppFermi

end

#print axioms GppFermi.doubling_matrix
#print axioms GppFermi.zero_density
#print axioms GppFermi.lifetime
#print axioms GppFermi.control_zero_matrix
