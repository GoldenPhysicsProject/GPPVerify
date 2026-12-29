/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Antenna gain, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Gain form stated;
unit, zero and isotropic cases exact. Optics prose only.
-/

noncomputable section

namespace GppAntennaGain

def gain (eff D : ℝ) : ℝ := eff * D

theorem unit_eff (D : ℝ) : gain 1 D = D := by
  unfold gain
  ring

theorem zero_eff (D : ℝ) : gain 0 D = 0 := by
  unfold gain
  ring

theorem isotropic (eff : ℝ) : gain eff 1 = eff := by
  unfold gain
  ring

end GppAntennaGain

end

#print axioms GppAntennaGain.unit_eff
#print axioms GppAntennaGain.zero_eff
#print axioms GppAntennaGain.isotropic
