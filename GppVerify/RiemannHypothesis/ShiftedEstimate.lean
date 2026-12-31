/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DeriveGrowth
import Mathlib.Tactic

/-!
# Shifted estimate from logarithmic increments

If archimedean diagonal increments dominate logarithmic
increments, the shifted logarithmic estimate follows by
telescoping (`shifted_estimate_of_increments`), and with it
logarithmic growth.  Heuristic reading: archimedean weight
integral over each frequency shell contributes at least the
logarithmic increment of that shell; verifying the increment
bound from the archimedean term is the named obligation.
Heuristic reading: shifted control fails prime-lag matching
earlier, at the prime step.
-/

noncomputable section

namespace GppShiftedEstimate

open GppArchTermGrowth GppDeriveGrowth

/-- Log increments telescope to shifted estimate. -/
theorem shifted_estimate_of_increments
    (arch : ℕ → ℝ) {c bound : ℝ} (_hc : 0 ≤ c)
    (h0 : c * Real.log 2 - bound ≤ arch 0)
    (hinc : ∀ N : ℕ, c * (Real.log ((N : ℝ) + 3) - Real.log ((N : ℝ) + 2))
      ≤ arch (N + 1) - arch N) :
    ∀ N : ℕ, c * Real.log ((N : ℝ) + 2) - bound ≤ arch N := by
  intro N
  induction N with
  | zero =>
      simpa using h0
  | succ N ih =>
      have hstep := hinc N
      have hcast : ((N + 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      linarith

/-- Increments give logarithmic growth. -/
theorem archLogGrowth_of_increments
    (arch : ℕ → ℝ) {c bound : ℝ} (hc : 0 ≤ c)
    (h0 : c * Real.log 2 - bound ≤ arch 0)
    (hinc : ∀ N : ℕ, c * (Real.log ((N : ℝ) + 3) - Real.log ((N : ℝ) + 2))
      ≤ arch (N + 1) - arch N) :
    ArchLogGrowth arch c bound :=
  archLogGrowth_of_shifted arch hc
    (shifted_estimate_of_increments arch hc h0 hinc)

end GppShiftedEstimate

end

#print axioms GppShiftedEstimate.shifted_estimate_of_increments
#print axioms GppShiftedEstimate.archLogGrowth_of_increments
