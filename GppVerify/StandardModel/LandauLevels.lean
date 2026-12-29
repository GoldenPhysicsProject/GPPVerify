/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Landau levels, finite exact form

Dynamics joint (Daniel, 2026-12-28). Form `E_n = ω_c (n + 1/2)`
stated: equal spacing, ground value, degenerate control.
Derivation prose only.
-/

noncomputable section

namespace GppLandau

def energy (ω : ℝ) (n : ℕ) : ℝ := ω * (n + 1/2)

theorem spacing (ω : ℝ) (n : ℕ) :
    energy ω (n + 1) - energy ω n = ω := by
  unfold energy
  push_cast
  ring

theorem ground (ω : ℝ) : energy ω 0 = ω / 2 := by
  unfold energy
  simp
  ring

theorem control (n : ℕ) : energy 0 n = 0 := by
  unfold energy
  simp

end GppLandau

end

#print axioms GppLandau.spacing
#print axioms GppLandau.ground
#print axioms GppLandau.control
