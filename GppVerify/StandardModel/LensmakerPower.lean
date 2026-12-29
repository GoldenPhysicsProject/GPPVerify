/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Lensmaker power, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Power form stated;
unit, glass and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppLensmakerPower

def power (n C : ℝ) : ℝ := (n - 1) * C

theorem unit (C : ℝ) : power 1 C = 0 := by
  unfold power
  ring

theorem glass (C : ℝ) : power (3 / 2) C = C / 2 := by
  unfold power
  ring

theorem extract (n C : ℝ) (h : n - 1 ≠ 0) : power n C / (n - 1) = C := by
  unfold power
  field_simp

end GppLensmakerPower

end

#print axioms GppLensmakerPower.unit
#print axioms GppLensmakerPower.glass
#print axioms GppLensmakerPower.extract
