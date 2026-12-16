/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.HausdorffFiniteLayer
import Mathlib.Tactic

/-!
# HCM no-go, finite layer: normalization does not rescue finite order

`HausdorffFiniteLayer` proves no finite order of the Hausdorff
conditions characterizes moment sequences, with counterexample
family `K, 1, 0, 0, …` whose mass `a 0 = K` grows with the order.
This module is the normalized form: for every finite `K` there is
a sequence with `a 0 = 1` passing every completely-monotone
condition of order `≤ K`, failing order `K + 1` at `n = 0`, and
hence neither completely monotone nor a Hausdorff moment sequence
(`normalized_finiteLayer_not_sufficient`). Probability-mass
normalization is not the missing hypothesis at any finite order.
-/

namespace GppHcmNoGoFinite

open GppHausdorffFinite

/-- A completely monotone sequence: every iterated signed
difference is nonnegative. -/
def IsCompletelyMonotoneSeq (a : ℕ → ℝ) : Prop :=
  ∀ k n : ℕ, 0 ≤ iterDiff k a n

/-- Hausdorff moment sequences are completely monotone. -/
theorem isCompletelyMonotoneSeq_of_hausdorffMoment {a : ℕ → ℝ}
    (ha : IsHausdorffMoment a) : IsCompletelyMonotoneSeq a :=
  fun k n => hausdorffMoment_iteratedDiff_nonneg ha k n

/-- The normalized counterexample family:
`1, 2 / (2K + 1), 0, 0, …`. -/
noncomputable def normalizedCounterexample (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 / (2 * K + 1)
  | _ + 2 => 0

theorem normalizedCounterexample_zero (K : ℕ) :
    normalizedCounterexample K 0 = 1 := rfl

theorem iterDiff_normalized_ge_two (K k m : ℕ) :
    iterDiff k (normalizedCounterexample K) (m + 2) = 0 := by
  induction k generalizing m with
  | zero => simp [iterDiff, normalizedCounterexample]
  | succ k ih =>
    rw [iterDiff, ih]
    have h := ih (m + 1)
    simp only [Nat.add_assoc] at h
    rw [show m + 2 + 1 = (m + 1) + 2 by ring, h, sub_zero]

theorem iterDiff_normalized_one (K k : ℕ) :
    iterDiff k (normalizedCounterexample K) 1 = 2 / (2 * K + 1) := by
  induction k with
  | zero => simp [iterDiff, normalizedCounterexample]
  | succ k ih =>
    rw [iterDiff, ih, iterDiff_normalized_ge_two K k 0, sub_zero]

theorem iterDiff_normalized_zero (K k : ℕ) :
    iterDiff k (normalizedCounterexample K) 0 =
      1 - k * (2 / (2 * K + 1)) := by
  induction k with
  | zero => simp [iterDiff, normalizedCounterexample]
  | succ k ih =>
    rw [iterDiff, ih, iterDiff_normalized_one]
    push_cast
    ring

/-- **HCM finite no-go, normalized:** for every finite `K`, a
sequence of mass `1` passes every completely-monotone condition
of order `≤ K` and is neither completely monotone nor a
Hausdorff moment sequence, failing order `K + 1` at `n = 0` by
exactly `-1 / (2K + 1)`. -/
theorem normalized_finiteLayer_not_sufficient (K : ℕ) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧
      (∀ k ≤ K, ∀ n : ℕ, 0 ≤ iterDiff k a n) ∧
      iterDiff (K + 1) a 0 = -1 / (2 * K + 1) ∧
      ¬ IsCompletelyMonotoneSeq a ∧ ¬ IsHausdorffMoment a := by
  have hpos : (0 : ℝ) < 2 * K + 1 := by positivity
  refine ⟨normalizedCounterexample K, rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk n
    match n with
    | 0 =>
      rw [iterDiff_normalized_zero]
      have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
      rw [sub_nonneg]
      have hle : (k : ℝ) * (2 / (2 * K + 1)) ≤
          (K : ℝ) * (2 / (2 * K + 1)) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      refine hle.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      push_cast
      nlinarith
    | 1 =>
      rw [iterDiff_normalized_one]
      positivity
    | m + 2 => rw [iterDiff_normalized_ge_two]
  · rw [iterDiff_normalized_zero]
    field_simp
    push_cast
    ring
  · intro h
    have hnonneg := h (K + 1) 0
    rw [iterDiff_normalized_zero] at hnonneg
    have : (1 : ℝ) - (K + 1) * (2 / (2 * K + 1)) = -1 / (2 * K + 1) := by
      field_simp
      push_cast
      ring
    push_cast at hnonneg
    rw [this] at hnonneg
    have : (-1 : ℝ) / (2 * K + 1) < 0 := by
      apply div_neg_of_neg_of_pos (by norm_num) hpos
    linarith
  · intro h
    have hnotcm : ¬ IsCompletelyMonotoneSeq (normalizedCounterexample K) := by
      intro hcm
      have hnonneg := hcm (K + 1) 0
      rw [iterDiff_normalized_zero] at hnonneg
      have heq : (1 : ℝ) - (K + 1) * (2 / (2 * K + 1)) =
          -1 / (2 * K + 1) := by
        field_simp
        push_cast
        ring
      push_cast at hnonneg
      rw [heq] at hnonneg
      have hneg : (-1 : ℝ) / (2 * K + 1) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) hpos
      linarith
    exact hnotcm (isCompletelyMonotoneSeq_of_hausdorffMoment h)

end GppHcmNoGoFinite

#print axioms GppHcmNoGoFinite.isCompletelyMonotoneSeq_of_hausdorffMoment
#print axioms GppHcmNoGoFinite.normalized_finiteLayer_not_sufficient
