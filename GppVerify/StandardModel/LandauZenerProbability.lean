/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Landau-Zener probability, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `P = exp(-2πΓ)` stated:
zero coupling, doubling, bounds, negative control. Derivation
prose only.
-/

noncomputable section

namespace GppLandauZener

def prob (Γ : ℝ) : ℝ := Real.exp (-2 * Real.pi * Γ)

theorem zero_coupling : prob 0 = 1 := by
  unfold prob
  simp

theorem doubling (Γ : ℝ) : prob (2 * Γ) = (prob Γ) ^ 2 := by
  unfold prob
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem bounds {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    0 < prob Γ ∧ prob Γ ≤ 1 := by
  constructor
  · unfold prob
    exact Real.exp_pos _
  · unfold prob
    apply Real.exp_le_one_iff.mpr
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith

theorem control_negative {Γ : ℝ} (hΓ : Γ < 0) :
    1 < prob Γ := by
  unfold prob
  rw [Real.one_lt_exp_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

end GppLandauZener

end

#print axioms GppLandauZener.zero_coupling
#print axioms GppLandauZener.doubling
#print axioms GppLandauZener.bounds
#print axioms GppLandauZener.control_negative
