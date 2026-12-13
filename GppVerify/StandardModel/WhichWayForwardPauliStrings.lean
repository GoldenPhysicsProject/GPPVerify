/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic

/-!
# Which Way Is Forward: Pauli strings on the Cl(2,2) carrier

The finite Pauli-string algebra of the orientation carrier: the two
generators square to `+1`, anticommute, and their product squares to
`-1` — the split signature `(2,2)` in miniature, two plus directions
and the bivector carrying the minus.
-/

namespace GppWWIFPauliStrings

open Matrix

/-- Pauli X as a 2x2 complex matrix. -/
def sigX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli Z as a 2x2 complex matrix. -/
def sigZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem sigX_sq : sigX * sigX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigX, mul_apply, Fin.sum_univ_two]

theorem sigZ_sq : sigZ * sigZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigZ, mul_apply, Fin.sum_univ_two]

theorem anticommute : sigX * sigZ + sigZ * sigX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigX, sigZ, mul_apply, Fin.sum_univ_two]

/-- The bivector string squares to -1: the minus directions of (2,2). -/
theorem bivector_sq : (sigX * sigZ) * (sigX * sigZ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigX, sigZ, mul_apply, Fin.sum_univ_two]

end GppWWIFPauliStrings

#print axioms GppWWIFPauliStrings.sigX_sq
#print axioms GppWWIFPauliStrings.sigZ_sq
#print axioms GppWWIFPauliStrings.anticommute
#print axioms GppWWIFPauliStrings.bivector_sq
