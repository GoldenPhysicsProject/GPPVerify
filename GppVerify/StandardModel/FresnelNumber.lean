/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Fresnel number, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Number form stated;
unit, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppFresnelNumber

def num (a lam L : ℝ) : ℝ := a ^ 2 / (lam * L)

theorem unit (a lam L : ℝ) (h : a ^ 2 = lam * L) (hL : lam * L ≠ 0) :
    num a lam L = 1 := by
  unfold num
  rw [h]
  exact div_self hL

theorem double_L (a lam L : ℝ) : num a lam (2 * L) = num a lam L / 2 := by
  unfold num
  ring

theorem extract (a lam L : ℝ) (hL : lam * L ≠ 0) :
    num a lam L * (lam * L) = a ^ 2 := by
  unfold num
  exact div_mul_cancel₀ _ hL

end GppFresnelNumber

end

#print axioms GppFresnelNumber.unit
#print axioms GppFresnelNumber.double_L
#print axioms GppFresnelNumber.extract
