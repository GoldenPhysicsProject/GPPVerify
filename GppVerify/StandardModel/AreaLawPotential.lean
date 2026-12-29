/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Area law versus perimeter law, finite exact algebra

Dynamics joint (Daniel, 2026-12-28). Hypothesis forms
`W = exp(-σ R T)` and `W = exp(-μ (R + T))`: exact potential
extraction distinguishing linear `σR` from constant-plus-`μR/T`.
Confinement proof and continuum limit open.
-/

noncomputable section

namespace GppAreaLaw

theorem area_potential {σ R T : ℝ} (hT : T ≠ 0) :
    -Real.log (Real.exp (-σ * R * T)) / T = σ * R := by
  rw [Real.log_exp]
  field_simp
  ring

theorem perimeter_potential {μ R T : ℝ} (hT : T ≠ 0) :
    -Real.log (Real.exp (-μ * (R + T))) / T = μ * (R / T + 1) := by
  rw [Real.log_exp]
  field_simp
  ring

/-- Distinguishing: area potential at `2R` doubles, perimeter
potential difference is `μ R / T`. -/
theorem distinguishing {σ μ R T : ℝ} (hT : T ≠ 0) :
    σ * (2 * R) = 2 * (σ * R) ∧
      μ * ((2 * R) / T + 1) - μ * (R / T + 1) = μ * R / T := by
  constructor
  · ring
  · field_simp
    ring

end GppAreaLaw

end

#print axioms GppAreaLaw.area_potential
#print axioms GppAreaLaw.perimeter_potential
#print axioms GppAreaLaw.distinguishing
