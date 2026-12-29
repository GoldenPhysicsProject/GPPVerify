/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Noise figure, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Figure form stated;
unit, double and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppNoiseFigure

def figure (snrIn snrOut : ℝ) : ℝ := snrIn / snrOut

theorem unit (snr : ℝ) (h : snr ≠ 0) : figure snr snr = 1 := by
  unfold figure
  exact div_self h

theorem double (snr : ℝ) (h : snr ≠ 0) : figure snr (snr / 2) = 2 := by
  unfold figure
  field_simp

theorem extract (snrIn snrOut : ℝ) (h : snrOut ≠ 0) :
    figure snrIn snrOut * snrOut = snrIn := by
  unfold figure
  exact div_mul_cancel₀ snrIn h

end GppNoiseFigure

end

#print axioms GppNoiseFigure.unit
#print axioms GppNoiseFigure.double
#print axioms GppNoiseFigure.extract
