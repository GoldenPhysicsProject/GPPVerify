/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.Threshold443ConjectureFinite
import Mathlib.Tactic

/-!
# Separation assembly conjecture, finite layer

Touchstone quantitative separation, BamBam assembly,
Daniel 2026-12-24: F sigma <= -S (sigma-1/2) sigma>=1/2
plus slope S >= log 2 c sqrt N gives
F sigma <= -log 2 c sqrt N (sigma-1/2), separation
grows sqrt N. Failure log: sinh vehicle friction
sqrt_eq_rpow, field_simp, self_le_sinh_iff collected.
`s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppSeparationAssemblyConjectureFinite

theorem separation_ge_of_slope {F S c N σ : ℝ}
    (hσ : 1 / 2 ≤ σ) (hc : 0 ≤ c)
    (hF : F ≤ -S * (σ - 1 / 2))
    (hS : Real.log 2 * c * Real.sqrt N ≤ S) :
    F ≤ -(Real.log 2 * c * Real.sqrt N) * (σ - 1 / 2) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcoef : 0 ≤ Real.log 2 * c * Real.sqrt N := by positivity
  have hmul : (Real.log 2 * c * Real.sqrt N) * (σ - 1 / 2)
      ≤ S * (σ - 1 / 2) :=
    mul_le_mul_of_nonneg_right hS (by linarith [hσ])
  linarith [hF, hmul]

end GppSeparationAssemblyConjectureFinite

end

#print axioms GppSeparationAssemblyConjectureFinite.separation_ge_of_slope
