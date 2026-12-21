/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The finite weighted Schur test

For a finite index set `S`, a symmetric nonnegative kernel `G`, positive weights `w`
and a constant `C` with `∑_{n∈S} G m n · w n ≤ C · w m` for every `m ∈ S`, every
nonnegative `a` satisfies
`∑_{m,n∈S} a m · a n · G m n ≤ C ∑_{m∈S} a m ^ 2`.
This is the standard Schur test, proved here in finite form (the form that feeds the
Hilbert-space norm bound of `Φ_{g₁}`).
-/

namespace GppPhiG1SchurFinite

open Finset

theorem amgm_weighted (x y t : ℝ) (ht : 0 < t) : 2 * x * y ≤ x ^ 2 * t + y ^ 2 / t := by
  rw [← sub_nonneg]
  have h : x ^ 2 * t + y ^ 2 / t - 2 * x * y = (x * t - y) ^ 2 / t := by
    field_simp
    ring
  rw [h]
  positivity

/-- The finite weighted Schur test. -/
theorem schur_finite {ι : Type*} (S : Finset ι) (G : ι → ι → ℝ)
    (hG0 : ∀ m n, 0 ≤ G m n) (hGs : ∀ m n, G m n = G n m)
    (w : ι → ℝ) (hw : ∀ m, 0 < w m) (C : ℝ)
    (hrow : ∀ m ∈ S, ∑ n ∈ S, G m n * w n ≤ C * w m)
    (a : ι → ℝ) :
    ∑ m ∈ S, ∑ n ∈ S, a m * a n * G m n ≤ C * ∑ m ∈ S, a m ^ 2 := by
  -- pointwise AM-GM
  have key : ∀ m n, a m * a n * G m n ≤
      (1 / 2) * (G m n * a m ^ 2 * (w n / w m)) +
      (1 / 2) * (G n m * a n ^ 2 * (w m / w n)) := by
    intro m n
    have h := amgm_weighted (a m) (a n) (w n / w m) (div_pos (hw n) (hw m))
    have e : a n ^ 2 / (w n / w m) = a n ^ 2 * (w m / w n) := by
      field_simp
    rw [e] at h
    rw [hGs n m]
    have hg := hG0 m n
    nlinarith [mul_le_mul_of_nonneg_left h hg]
  -- the first half sums to at most `(C/2) ∑ a²`
  have first : ∑ m ∈ S, ∑ n ∈ S, G m n * a m ^ 2 * (w n / w m) ≤ C * ∑ m ∈ S, a m ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have e : ∑ n ∈ S, G m n * a m ^ 2 * (w n / w m) =
        (a m ^ 2 / w m) * ∑ n ∈ S, G m n * w n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [e]
    calc (a m ^ 2 / w m) * ∑ n ∈ S, G m n * w n
        ≤ (a m ^ 2 / w m) * (C * w m) :=
          mul_le_mul_of_nonneg_left (hrow m hm) (div_nonneg (sq_nonneg _) (hw m).le)
      _ = C * a m ^ 2 := by
          have := (hw m).ne'
          field_simp
  -- the second half equals the first by swapping the sums
  have second : ∑ m ∈ S, ∑ n ∈ S, G n m * a n ^ 2 * (w m / w n) =
      ∑ m ∈ S, ∑ n ∈ S, G m n * a m ^ 2 * (w n / w m) := by
    rw [Finset.sum_comm]
  calc ∑ m ∈ S, ∑ n ∈ S, a m * a n * G m n
      ≤ ∑ m ∈ S, ∑ n ∈ S, ((1 / 2) * (G m n * a m ^ 2 * (w n / w m)) +
          (1 / 2) * (G n m * a n ^ 2 * (w m / w n))) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => key m n
    _ = (1 / 2) * ∑ m ∈ S, ∑ n ∈ S, G m n * a m ^ 2 * (w n / w m) +
          (1 / 2) * ∑ m ∈ S, ∑ n ∈ S, G n m * a n ^ 2 * (w m / w n) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * ∑ m ∈ S, a m ^ 2 := by
        rw [second]
        linarith

end GppPhiG1SchurFinite
