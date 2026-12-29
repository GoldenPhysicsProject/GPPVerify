/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Standing wave, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Wavelength form stated;
fundamental, second harmonic and extraction exact. Wave prose only.
-/

noncomputable section

namespace GppStandingWave

def wavelength (L n : ℝ) : ℝ := 2 * L / n

theorem fundamental (L : ℝ) : wavelength L 1 = 2 * L := by
  unfold wavelength
  ring

theorem second (L : ℝ) : wavelength L 2 = L := by
  unfold wavelength
  ring

theorem extract (L n : ℝ) (h : n ≠ 0) : n * wavelength L n = 2 * L := by
  unfold wavelength
  field_simp
  ring

end GppStandingWave

end

#print axioms GppStandingWave.fundamental
#print axioms GppStandingWave.second
#print axioms GppStandingWave.extract
