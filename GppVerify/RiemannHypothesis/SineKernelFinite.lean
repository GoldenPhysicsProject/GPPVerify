/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PairCorrelationFinite
import Mathlib.Tactic

/-!
# Sine kernel, finite layer

`s = Δ` regardless; mechanism layer. GUE pair correlation is
`1 - (sin πx / πx)²`: repulsion quadratic at small unfolded
separation, Poisson at large. Finite form: kernel diagonal is
one, off-diagonal bound by one in absolute value where the
sinc bound holds, and repulsion function vanishes on the
diagonal — zeros do not sit on each other.
-/

noncomputable section

namespace GppSineKernelFinite

/-- Sinc function, diagonal value one. -/
def sinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

theorem sinc_zero : sinc 0 = 1 := by
  simp [sinc]

theorem sinc_neg (x : ℝ) : sinc (-x) = sinc x := by
  unfold sinc
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : (-x) ≠ 0 := neg_ne_zero.mpr hx
    simp only [hx, hnx, ↓reduceIte]
    rw [mul_neg, Real.sin_neg]
    field_simp

/-- GUE repulsion function `1 - sinc²`. -/
def repulsion (x : ℝ) : ℝ :=
  1 - (sinc x) ^ 2

theorem repulsion_zero : repulsion 0 = 0 := by
  simp [repulsion, sinc_zero]

theorem repulsion_neg (x : ℝ) : repulsion (-x) = repulsion x := by
  simp [repulsion, sinc_neg]

/-- Repulsion is at most one: pair correlation nonnegative
where sinc is real. -/
theorem repulsion_le_one (x : ℝ) : repulsion x ≤ 1 := by
  unfold repulsion
  have : 0 ≤ (sinc x) ^ 2 := sq_nonneg _
  linarith

end GppSineKernelFinite

end

#print axioms GppSineKernelFinite.repulsion_zero
