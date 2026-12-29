/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Finesse, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Finesse form stated;
unit, halving and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppFinesse

def finesse (fsr width : ℝ) : ℝ := fsr / width

theorem unit (width : ℝ) (h : width ≠ 0) : finesse width width = 1 := by
  unfold finesse
  exact div_self h

theorem double_width (fsr width : ℝ) :
    finesse fsr (2 * width) = finesse fsr width / 2 := by
  unfold finesse
  ring

theorem extract (fsr width : ℝ) (h : width ≠ 0) :
    finesse fsr width * width = fsr := by
  unfold finesse
  exact div_mul_cancel₀ fsr h

end GppFinesse

end

#print axioms GppFinesse.unit
#print axioms GppFinesse.double_width
#print axioms GppFinesse.extract
