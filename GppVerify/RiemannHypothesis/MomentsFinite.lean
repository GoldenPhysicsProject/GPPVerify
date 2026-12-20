/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SineKernelFinite
import Mathlib.Tactic

/-!
# Moments, finite layer

`s = Δ` regardless; mechanism layer. Keating–Snaith moments:
`2k`-th moment grows like `(log T)^{k²}` times arithmetic
factor. Finite form: moment exponent is `k²`, quadratic in
`k`, symmetric under `k ↦ -k`, and the arithmetic factor is
named data from prime products. Random-matrix exponent and
prime arithmetic meet exactly here.
-/

noncomputable section

namespace GppMomentsFinite

/-- Moment exponent `k²`. -/
def momentExponent (k : ℝ) : ℝ :=
  k ^ 2

theorem momentExponent_nonneg (k : ℝ) :
    0 ≤ momentExponent k :=
  sq_nonneg k

theorem momentExponent_neg (k : ℝ) :
    momentExponent (-k) = momentExponent k := by
  simp [momentExponent]

theorem momentExponent_one : momentExponent 1 = 1 := by
  simp [momentExponent]

theorem momentExponent_two : momentExponent 2 = 4 := by
  simp [momentExponent]
  norm_num

/-- Moment growth factor at height `T`, finite form. -/
def momentGrowth (k T : ℝ) : ℝ :=
  (Real.log T) ^ (momentExponent k)

theorem momentGrowth_one (T : ℝ) :
    momentGrowth 1 T = Real.log T := by
  simp [momentGrowth, momentExponent]

end GppMomentsFinite

end

#print axioms GppMomentsFinite.momentExponent_neg
