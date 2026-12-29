/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Optical theorem, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `Im f(0) = kσ/(4π)`
stated: extraction, doubling, zero, negative control. Derivation
prose only.
-/

noncomputable section

namespace GppOptical

def imForward (k σ : ℝ) : ℝ := k * σ / (4 * Real.pi)

theorem extraction {k σ : ℝ} (hk : k ≠ 0) :
    4 * Real.pi * imForward k σ / k = σ := by
  unfold imForward
  field_simp
  ring

theorem doubling (k σ : ℝ) :
    imForward k (2 * σ) = 2 * imForward k σ := by
  unfold imForward
  ring

theorem zero_cross_section (k : ℝ) : imForward k 0 = 0 := by
  unfold imForward
  simp

theorem control_negative {k σ : ℝ} (hk : 0 < k) (hσ : σ < 0) :
    imForward k σ < 0 := by
  unfold imForward
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg hk hσ
  · positivity

end GppOptical

end

#print axioms GppOptical.extraction
#print axioms GppOptical.doubling
#print axioms GppOptical.zero_cross_section
#print axioms GppOptical.control_negative
