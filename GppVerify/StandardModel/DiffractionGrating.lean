/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Diffraction grating, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Sine form stated;
zero, first and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppDiffractionGrating

def sine (m lam d : ℝ) : ℝ := m * lam / d

theorem zero (lam d : ℝ) : sine 0 lam d = 0 := by
  unfold sine
  ring

theorem first (lam : ℝ) (h : lam ≠ 0) : sine 1 lam lam = 1 := by
  unfold sine
  field_simp

theorem extract (m lam d : ℝ) (h : d ≠ 0) : d * sine m lam d = m * lam := by
  unfold sine
  field_simp

end GppDiffractionGrating

end

#print axioms GppDiffractionGrating.zero
#print axioms GppDiffractionGrating.first
#print axioms GppDiffractionGrating.extract
