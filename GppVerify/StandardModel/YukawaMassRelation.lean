/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Yukawa mass relation, finite exact algebra

Dynamics joint (Daniel, 2026-12-28). Doublet convention
`m_f = y_f v / √2`, tied to the Higgs minimizer module's
`v² = μ² / λ`. The load-bearing statement is convention-independent:
mass ratios equal Yukawa ratios, `v` cancels. Control: `v = 0` gives
all masses zero regardless of `y` (unbroken phase). Yukawa values
themselves are open.
-/

noncomputable section

namespace GppYukawa

/-- Fermion mass from Yukawa coupling and vacuum value. -/
def mass (y v : ℝ) : ℝ := y * v / Real.sqrt 2

/-- **Mass ratio equals Yukawa ratio**, `v` cancels. -/
theorem mass_ratio {y1 y2 v : ℝ} (hy2 : y2 ≠ 0) (hv : v ≠ 0) :
    mass y1 v / mass y2 v = y1 / y2 := by
  unfold mass
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

/-- **Zero Yukawa iff zero mass** when `v ≠ 0`. -/
theorem mass_eq_zero_iff {y v : ℝ} (hv : v ≠ 0) :
    mass y v = 0 ↔ y = 0 := by
  unfold mass
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · intro h
    have : y * v = 0 := by
      exact (div_eq_zero_iff.mp h).resolve_right hs
    exact (mul_eq_zero.mp this).resolve_right hv
  · intro h
    rw [h]
    simp

/-- **Control, unbroken phase:** `v = 0` gives zero mass for every
Yukawa coupling. -/
theorem mass_zero_of_v_zero (y : ℝ) : mass y 0 = 0 := by
  unfold mass
  simp

/-- **W-mass ratio:** with `m_W = g v / 2`, `m_f / m_W = √2 y_f / g`. -/
theorem mass_over_w {y v g : ℝ} (hv : v ≠ 0) (hg : g ≠ 0) :
    mass y v / (g * v / 2) = Real.sqrt 2 * y / g := by
  unfold mass
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hsq]

/-- **Yukawa recovered from mass:** `y = √2 m / v`. -/
theorem yukawa_of_mass {y v : ℝ} (hv : v ≠ 0) :
    Real.sqrt 2 * mass y v / v = y := by
  unfold mass
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

end GppYukawa

end

#print axioms GppYukawa.mass_ratio
#print axioms GppYukawa.mass_eq_zero_iff
#print axioms GppYukawa.mass_zero_of_v_zero
#print axioms GppYukawa.mass_over_w
#print axioms GppYukawa.yukawa_of_mass
