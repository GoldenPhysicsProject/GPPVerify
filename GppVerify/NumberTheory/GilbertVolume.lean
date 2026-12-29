/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Gilbert volume, finite exact cases

Langlands joint (Daniel, 2026-12-28). Radius-two volume form stated;
example, unit and control cases exact. Code prose only.
-/

noncomputable section

namespace GppGilbertVolume

def volume (n : ℝ) : ℝ := 1 + n + n * (n - 1) / 2

theorem example_case : volume 7 = 29 := by
  unfold volume
  norm_num

theorem unit : volume 1 = 2 := by
  unfold volume
  norm_num

theorem control : volume 7 ≠ 28 := by
  unfold volume
  norm_num

end GppGilbertVolume

end

#print axioms GppGilbertVolume.example_case
#print axioms GppGilbertVolume.unit
#print axioms GppGilbertVolume.control
