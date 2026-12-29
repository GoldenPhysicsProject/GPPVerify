/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Closed pipe, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Wavelength form stated;
fundamental, second mode and extraction exact. Wave prose only.
-/

noncomputable section

namespace GppClosedPipe

def wavelength (L n : ℝ) : ℝ := 4 * L / (2 * n - 1)

theorem fundamental (L : ℝ) : wavelength L 1 = 4 * L := by
  unfold wavelength
  ring

theorem second (L : ℝ) : wavelength L 2 = 4 * L / 3 := by
  unfold wavelength
  ring

theorem extract (L n : ℝ) (h : 2 * n - 1 ≠ 0) :
    (2 * n - 1) * wavelength L n = 4 * L := by
  unfold wavelength
  field_simp

end GppClosedPipe

end

#print axioms GppClosedPipe.fundamental
#print axioms GppClosedPipe.second
#print axioms GppClosedPipe.extract
