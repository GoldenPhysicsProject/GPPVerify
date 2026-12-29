/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Doppler shift, finite exact values

Dynamics joint (Daniel, 2026-12-28). Classical shift form stated;
rest, approach and recession values exact. Relativistic prose only.
-/

noncomputable section

namespace GppDoppler

def shifted (f c v : ℝ) : ℝ := f * (c + v) / c

theorem rest (f c : ℝ) (hc : c ≠ 0) : shifted f c 0 = f := by
  unfold shifted
  field_simp
  ring

theorem approach (f c : ℝ) (hc : c ≠ 0) : shifted f c c = 2 * f := by
  unfold shifted
  field_simp
  ring

theorem recede_half (f c : ℝ) (hc : c ≠ 0) :
    shifted f c (-c / 2) = f / 2 := by
  unfold shifted
  field_simp
  ring

end GppDoppler

end

#print axioms GppDoppler.rest
#print axioms GppDoppler.approach
#print axioms GppDoppler.recede_half
