/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# G/T ratio, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Ratio form stated;
unit, double and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppGtRatio

def ratio (G T : ℝ) : ℝ := G / T

theorem unit (G : ℝ) (h : G ≠ 0) : ratio G G = 1 := by
  unfold ratio
  exact div_self h

theorem double (G : ℝ) (h : G ≠ 0) : ratio G (G / 2) = 2 := by
  unfold ratio
  field_simp

theorem extract (G T : ℝ) (h : T ≠ 0) : ratio G T * T = G := by
  unfold ratio
  exact div_mul_cancel₀ G h

end GppGtRatio

end

#print axioms GppGtRatio.unit
#print axioms GppGtRatio.double
#print axioms GppGtRatio.extract
