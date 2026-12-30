/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Custodial rho, tree-level exact algebra

Dynamics joint (Daniel, 2026-12-28). `mW = g v / 2`,
`mZ = √(g² + g'²) v / 2`, `cos θW = g / √(g² + g'²)`: exact
`mW = mZ cos θW` and `ρ = 1`. Triplet defect `δ` is an input;
loop corrections open. Values input.
-/

noncomputable section

namespace GppRho

theorem mW_eq {g gp v : ℝ} (hg : 0 < g) :
    g * v / 2 =
      (Real.sqrt (g ^ 2 + gp ^ 2) * v / 2) *
        (g / Real.sqrt (g ^ 2 + gp ^ 2)) := by
  have hpos : 0 < Real.sqrt (g ^ 2 + gp ^ 2) := by
    apply Real.sqrt_pos.mpr
    positivity
  field_simp

theorem rho_eq_one {g gp v : ℝ} (hg : 0 < g) (hv : v ≠ 0) :
    (g * v / 2) ^ 2 /
        ((Real.sqrt (g ^ 2 + gp ^ 2) * v / 2) ^ 2 *
          (g / Real.sqrt (g ^ 2 + gp ^ 2)) ^ 2) = 1 := by
  have hpos : 0 < Real.sqrt (g ^ 2 + gp ^ 2) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hsq : Real.sqrt (g ^ 2 + gp ^ 2) ^ 2 = g ^ 2 + gp ^ 2 :=
    Real.sq_sqrt (by positivity)
  field_simp

theorem sin_sq {g gp : ℝ} (hg : 0 < g) :
    1 - (g / Real.sqrt (g ^ 2 + gp ^ 2)) ^ 2 =
      gp ^ 2 / (g ^ 2 + gp ^ 2) := by
  have hpos : (0:ℝ) < g ^ 2 + gp ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

/-- **Control:** triplet defect input `δ` in numerator gives `ρ = 1 + δ`. -/
theorem defect_input {mWsq denom δ : ℝ} (hdenom : denom ≠ 0)
    (h : mWsq = (1 + δ) * denom) : mWsq / denom = 1 + δ := by
  rw [h]
  field_simp

end GppRho

end

#print axioms GppRho.mW_eq
#print axioms GppRho.rho_eq_one
#print axioms GppRho.sin_sq
#print axioms GppRho.defect_input
