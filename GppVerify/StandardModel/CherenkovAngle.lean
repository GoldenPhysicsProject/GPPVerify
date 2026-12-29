/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Cherenkov angle, finite threshold form

Dynamics joint (Daniel, 2026-12-28). Cosine form `1/(nβ)` stated;
threshold, doubled product, sub-threshold control exact.
Derivation prose only.
-/

noncomputable section

namespace GppCherenkov

def cosAngle (n β : ℝ) : ℝ := 1 / (n * β)

theorem threshold {n β : ℝ} (h : n * β = 1) :
    cosAngle n β = 1 := by
  unfold cosAngle
  rw [h]
  norm_num

theorem doubled {n β : ℝ} (h : n * β = 2) :
    cosAngle n β = 1 / 2 := by
  unfold cosAngle
  rw [h]

theorem control_subthreshold {n β : ℝ}
    (hpos : 0 < n * β) (h : n * β < 1) :
    1 < cosAngle n β := by
  unfold cosAngle
  rw [one_lt_div hpos]
  exact h

end GppCherenkov

end

#print axioms GppCherenkov.threshold
#print axioms GppCherenkov.doubled
#print axioms GppCherenkov.control_subthreshold
