/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Parallel resistance, finite exact form

Dynamics joint (Daniel, 2026-12-28). Equivalent resistance stated;
equal case, scaling and control exact. Circuit prose only.
-/

noncomputable section

namespace GppParallelResistance

def equiv (R1 R2 : ℝ) : ℝ := R1 * R2 / (R1 + R2)

theorem equal {R : ℝ} (hR : R ≠ 0) :
    equiv R R = R / 2 := by
  unfold equiv
  field_simp
  ring

theorem scaling (R1 R2 : ℝ) :
    equiv (2 * R1) (2 * R2) = 2 * equiv R1 R2 := by
  unfold equiv
  by_cases h : R1 + R2 = 0
  · have h2 : 2 * R1 + 2 * R2 = 0 := by linarith
    rw [h, h2]
    simp
  · field_simp
    ring

theorem control_not_single {R : ℝ} (hR : R ≠ 0) :
    equiv R R ≠ R := by
  rw [equal hR]
  intro h
  apply hR
  linarith

end GppParallelResistance

end

#print axioms GppParallelResistance.equal
#print axioms GppParallelResistance.scaling
#print axioms GppParallelResistance.control_not_single
