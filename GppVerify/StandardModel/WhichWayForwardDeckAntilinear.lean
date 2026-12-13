/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: antilinear half-flip obstruction

Appendix inventory (WWIF v32): the antilinear half-flip obstruction.
An antilinear scalar map `z ↦ a * conj z` squares to multiplication by
`|a|^2 ≥ 0`, never `-1`: the Kramers sign cannot live on a one complex
dimensional carrier; the half-flip needs the doubled carrier.
-/

namespace GppWWIFDeckAntilinear

open Complex

/-- Antilinear scalar map. -/
def anti (a z : ℂ) : ℂ := a * (starRingEnd ℂ) z

theorem anti_anti (a z : ℂ) :
    anti a (anti a z) = (a * (starRingEnd ℂ) a) * z := by
  simp [anti, map_mul]
  ring

/-- The square coefficient is a nonnegative real: never -1. -/
theorem anti_sq_nonneg (a : ℂ) :
    0 ≤ (a * (starRingEnd ℂ) a).re ∧ (a * (starRingEnd ℂ) a).im = 0 := by
  constructor
  · rw [mul_conj]
    simp [Complex.normSq_nonneg]
  · rw [mul_conj]
    simp

theorem anti_sq_ne_neg_one (a : ℂ) :
    a * (starRingEnd ℂ) a ≠ -1 := by
  intro h
  have hre := (anti_sq_nonneg a).1
  rw [h] at hre
  simp at hre
  linarith

end GppWWIFDeckAntilinear

#print axioms GppWWIFDeckAntilinear.anti_anti
#print axioms GppWWIFDeckAntilinear.anti_sq_nonneg
#print axioms GppWWIFDeckAntilinear.anti_sq_ne_neg_one
