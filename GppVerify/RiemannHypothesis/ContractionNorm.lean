/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.SolveSystem
import Mathlib.Tactic

/-!
# Contraction norm for the tail operator: uniqueness, and the falsifier

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. Solving the coefficient system is a fixed point of the
tail operator. This module states the contraction route exactly.

For positive weights `w`, the weighted distance is
`weightedDist w a b = ⨆ q, |a q - b q| / w q`.
`TailContraction τ w L` says the tail operator contracts this
distance by `L` pointwise. `fixedPoint_unique_of_contraction`: with
`L < 1` and nonnegative weighted distance, the weighted distance
between fixed points is zero; pointwise equality then needs positive
weights and a bounded-above range (`eq_of_weightedDist_eq_zero`).
Existence by Banach iteration in the weighted space, and above all
whether prime targets admit weights with `L < 1`, are the named
obligations; neither is asserted. The prime coefficients grow like
`log p / √p`, so weights must grow at least that fast at primes while
the common-multiple tail sums still contract: that tension is the
falsifier. The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppContractionNorm

open GppSolveSystem

/-- Weighted sup distance between coefficient sequences. -/
def weightedDist (w a b : ℕ → ℝ) : ℝ :=
  ⨆ q : ℕ, |a q - b q| / w q

/-- **Tail contraction** in the weighted distance, pointwise form. -/
def TailContraction (τ w : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, ∀ q : ℕ,
    |tailOperator τ a q - tailOperator τ b q| / w q
      ≤ L * weightedDist w a b

/-- Contraction with `L < 1` and nonnegative weighted distance gives
weighted distance zero between fixed points. -/
theorem fixedPoint_unique_of_contraction {τ w a b : ℕ → ℝ} {L : ℝ}
    (hL : L < 1) (hcontr : TailContraction τ w L)
    (ha : tailOperator τ a = a) (hb : tailOperator τ b = b)
    (hfin : 0 ≤ weightedDist w a b) :
    weightedDist w a b = 0 := by
  have hle : weightedDist w a b ≤ L * weightedDist w a b := by
    unfold weightedDist
    apply ciSup_le
    intro q
    have h := hcontr a b q
    rw [ha, hb] at h
    exact h
  by_contra hne
  have hpos : 0 < weightedDist w a b := lt_of_le_of_ne hfin (Ne.symm hne)
  have : L * weightedDist w a b < weightedDist w a b := by
    have h1 : L * weightedDist w a b < 1 * weightedDist w a b :=
      mul_lt_mul_of_pos_right hL hpos
    simpa using h1
  linarith

/-- Pointwise equality at `q` from zero weighted distance, positive
weight at `q`, and a bounded-above range of weighted differences. -/
theorem eq_of_weightedDist_eq_zero {w a b : ℕ → ℝ} {q : ℕ}
    (hw : 0 < w q)
    (hbdd : BddAbove (Set.range fun q : ℕ => |a q - b q| / w q))
    (hzero : weightedDist w a b = 0) :
    a q = b q := by
  have hle : |a q - b q| / w q ≤ weightedDist w a b :=
    le_ciSup hbdd q
  rw [hzero] at hle
  have habs : |a q - b q| ≤ 0 := by
    have := (div_nonpos_iff).mp hle
    rcases this with ⟨-, h2⟩ | ⟨h1, -⟩
    · linarith
    · exact h1
  have : a q - b q = 0 := by
    have h := abs_nonpos_iff.mp habs
    exact h
  linarith

end GppContractionNorm

end

#print axioms GppContractionNorm.fixedPoint_unique_of_contraction
#print axioms GppContractionNorm.eq_of_weightedDist_eq_zero
