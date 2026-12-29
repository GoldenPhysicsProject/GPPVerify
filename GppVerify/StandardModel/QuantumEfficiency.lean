/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Quantum efficiency, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Efficiency form stated;
unit, half and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppQuantumEfficiency

def qe (electrons photons : ℝ) : ℝ := electrons / photons

theorem unit (photons : ℝ) (h : photons ≠ 0) : qe photons photons = 1 := by
  unfold qe
  exact div_self h

theorem half (photons : ℝ) (h : photons ≠ 0) : qe (photons / 2) photons = 1 / 2 := by
  unfold qe
  field_simp

theorem control (photons : ℝ) : qe 0 photons = 0 := by
  unfold qe
  ring

end GppQuantumEfficiency

end

#print axioms GppQuantumEfficiency.unit
#print axioms GppQuantumEfficiency.half
#print axioms GppQuantumEfficiency.control
