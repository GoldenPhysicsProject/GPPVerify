/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Free spectral range, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Range form stated constant absorbed;
unit, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppFreeSpectralRange

def fsr (C n L : ℝ) : ℝ := C / (n * L)

theorem unit (n L : ℝ) (h : n * L ≠ 0) : fsr (n * L) n L = 1 := by
  unfold fsr
  exact div_self h

theorem double_L (C n L : ℝ) : fsr C n (2 * L) = fsr C n L / 2 := by
  unfold fsr
  ring

theorem extract (C n L : ℝ) (h : n * L ≠ 0) : fsr C n L * (n * L) = C := by
  unfold fsr
  exact div_mul_cancel₀ C h

end GppFreeSpectralRange

end

#print axioms GppFreeSpectralRange.unit
#print axioms GppFreeSpectralRange.double_L
#print axioms GppFreeSpectralRange.extract
