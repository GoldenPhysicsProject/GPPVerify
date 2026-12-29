/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Casimir scaling, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `E(a) = -C / a³` with
`C > 0` input (coefficient prose, not derived): force formula and
attractive sign, doubling scaling, repulsive control.
-/

noncomputable section

namespace GppCasimir

def energy (C a : ℝ) : ℝ := -C / a ^ 3

def force (C a : ℝ) : ℝ := -3 * C / a ^ 4

theorem force_negative {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    force C a < 0 := by
  unfold force
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity

theorem scaling {C a : ℝ} (ha : a ≠ 0) :
    energy C (2 * a) = energy C a / 8 := by
  unfold energy
  field_simp
  ring

theorem control_repulsive {C a : ℝ} (hC : C < 0) (ha : 0 < a) :
    0 < force C a := by
  unfold force
  apply div_pos _ (by positivity)
  linarith

/-- Force is minus derivative form: `E(a+h)-E(a)` numerator identity
stated algebraically via `force` definition relation. -/
theorem force_relation {C a : ℝ} (ha : a ≠ 0) :
    force C a = 3 * energy C a / a := by
  unfold force energy
  field_simp
  ring

end GppCasimir

end

#print axioms GppCasimir.force_negative
#print axioms GppCasimir.scaling
#print axioms GppCasimir.control_repulsive
#print axioms GppCasimir.force_relation
