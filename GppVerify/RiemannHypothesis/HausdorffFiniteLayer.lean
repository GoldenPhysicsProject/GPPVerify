/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.BernsteinEasy
import Mathlib.Tactic

/-!
# Hausdorff moment sequences: the finite layer, and its limit

A Hausdorff moment sequence is `a n = ∫₀¹ xⁿ dμ` for a positive
measure `μ` on `[0,1]`. Its finite-difference signature is complete
monotonicity of the sequence: every iterated forward difference
with sign, `(-Δ)ᵏ a n ≥ 0`, because
`(-Δ)ᵏ a n = ∫₀¹ xⁿ (1-x)ᵏ dμ ≥ 0`
(`hausdorffMoment_iteratedDiff_nonneg`).

The finite layer at order `K` — the conditions `(-Δ)ᵏ a n ≥ 0`
for `k ≤ K` — is necessary at every `K` and sufficient at no
finite `K` (`finiteLayer_not_sufficient`, every `K`). The
counterexample family is `K, 1, 0, 0, …`: its iterated
differences at `0` are `K - k`, nonnegative for `k ≤ K` and
`-1` at `k = K + 1`. At `K = 1` the sequence `1, 9/10, 0, 0, …`
is the same phenomenon in miniature
(`finiteLayer_one_not_sufficient`). No finite truncation of the
Hausdorff conditions characterizes moment sequences. The full characterization is the
Hausdorff–Bernstein–Widder theorem, not in Mathlib and not
claimed here; this module is the finite layer and its exact
limit, building on the completely-monotone direction in
`BernsteinEasy`.
-/

open MeasureTheory Set

namespace GppHausdorffFinite

/-- Iterated signed forward difference of a sequence. -/
def iterDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a, n => a n
  | k + 1, a, n => iterDiff k a n - iterDiff k a (n + 1)

/-- A Hausdorff moment sequence of a positive measure on `[0,1]`. -/
def IsHausdorffMoment (a : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0 ∧
    ∀ n : ℕ, a n = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂μ

/-- **Finite layer, necessary at every order:** every iterated
signed difference of a Hausdorff moment sequence is nonnegative. -/
theorem hausdorffMoment_iteratedDiff_nonneg {a : ℕ → ℝ}
    (ha : IsHausdorffMoment a) (k n : ℕ) :
    0 ≤ iterDiff k a n := by
  obtain ⟨μ, hfin, _hμ, hrep⟩ := ha
  haveI := hfin
  have key : ∀ k n : ℕ,
      iterDiff k a n = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (1 - x) ^ k ∂μ := by
    intro k
    induction k with
    | zero =>
      intro n
      simp [iterDiff, hrep n]
    | succ k ih =>
      intro n
      rw [iterDiff, ih n, ih (n + 1), ← integral_sub]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
      · refine Integrable.mono' (integrableOn_const (s := Set.Icc (0:ℝ) 1) (C := (1:ℝ)))
          ?_ ?_
        · exact ((continuous_pow n).mul (continuous_const.sub continuous_id |>.pow k)).aestronglyMeasurable
        · refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) k))]
          exact mul_le_one₀ (pow_le_one₀ hx.1 hx.2)
            (pow_nonneg (sub_nonneg.mpr hx.2) k)
            (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
      · refine Integrable.mono' (integrableOn_const (s := Set.Icc (0:ℝ) 1) (C := (1:ℝ)))
          ?_ ?_
        · exact ((continuous_pow (n+1)).mul (continuous_const.sub continuous_id |>.pow k)).aestronglyMeasurable
        · refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (pow_nonneg hx.1 (n+1)) (pow_nonneg (sub_nonneg.mpr hx.2) k))]
          exact mul_le_one₀ (pow_le_one₀ hx.1 hx.2)
            (pow_nonneg (sub_nonneg.mpr hx.2) k)
            (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
  rw [key k n]
  apply integral_nonneg_of_ae
  refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
  exact mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) k)

/-- The order-1 finite layer does not suffice: `1, 9/10, 0, 0, …`
passes every condition of order `≤ 1` and fails order 2. -/
noncomputable def counterexampleSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 9 / 10
  | _ + 2 => 0

theorem counterexample_order_one (n : ℕ) :
    0 ≤ iterDiff 1 counterexampleSeq n := by
  match n with
  | 0 => norm_num [iterDiff, counterexampleSeq]
  | 1 => norm_num [iterDiff, counterexampleSeq]
  | m + 2 => simp [iterDiff, counterexampleSeq]

theorem counterexample_order_two_fails :
    iterDiff 2 counterexampleSeq 0 < 0 := by
  norm_num [iterDiff, counterexampleSeq]

/-- **No finite layer suffices, at `K = 1`:** a sequence passing
the order-`≤ 1` Hausdorff conditions need not be a Hausdorff
moment sequence. -/
theorem finiteLayer_one_not_sufficient :
    ¬ IsHausdorffMoment counterexampleSeq := by
  intro h
  have := hausdorffMoment_iteratedDiff_nonneg h 2 0
  have := counterexample_order_two_fails
  linarith

/-- The general-`K` counterexample family: `K, 1, 0, 0, …`. -/
noncomputable def counterexampleFamily (K : ℕ) : ℕ → ℝ
  | 0 => K
  | 1 => 1
  | _ + 2 => 0

theorem iterDiff_counterexampleFamily_ge_two (K k m : ℕ) :
    iterDiff k (counterexampleFamily K) (m + 2) = 0 := by
  induction k generalizing m with
  | zero => simp [iterDiff, counterexampleFamily]
  | succ k ih =>
    rw [iterDiff, ih]
    have h := ih (m + 1)
    simp only [Nat.add_assoc] at h
    rw [show m + 2 + 1 = (m + 1) + 2 by ring, h, sub_zero]

theorem iterDiff_counterexampleFamily_one (K k : ℕ) :
    iterDiff k (counterexampleFamily K) 1 = 1 := by
  induction k with
  | zero => simp [iterDiff, counterexampleFamily]
  | succ k ih =>
    rw [iterDiff, ih, iterDiff_counterexampleFamily_ge_two K k 0, sub_zero]

theorem iterDiff_counterexampleFamily_zero (K k : ℕ) :
    iterDiff k (counterexampleFamily K) 0 = (K : ℝ) - k := by
  induction k with
  | zero => simp [iterDiff, counterexampleFamily]
  | succ k ih =>
    rw [iterDiff, ih, iterDiff_counterexampleFamily_one]
    push_cast
    ring

/-- **No finite layer suffices, every `K`:** for each finite `K`
the sequence `K, 1, 0, 0, …` passes every Hausdorff condition of
order `≤ K` and is not a Hausdorff moment sequence, failing
order `K + 1` at `n = 0` by exactly `-1`. -/
theorem finiteLayer_not_sufficient (K : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k ≤ K, ∀ n : ℕ, 0 ≤ iterDiff k a n) ∧
      ¬ IsHausdorffMoment a := by
  refine ⟨counterexampleFamily K, ?_, ?_⟩
  · intro k hk n
    match n with
    | 0 =>
      rw [iterDiff_counterexampleFamily_zero]
      have : (k : ℝ) ≤ K := by exact_mod_cast hk
      linarith
    | 1 => rw [iterDiff_counterexampleFamily_one]; norm_num
    | m + 2 => rw [iterDiff_counterexampleFamily_ge_two]
  · intro h
    have hnonneg := hausdorffMoment_iteratedDiff_nonneg h (K + 1) 0
    rw [iterDiff_counterexampleFamily_zero] at hnonneg
    push_cast at hnonneg
    linarith

end GppHausdorffFinite

#print axioms GppHausdorffFinite.hausdorffMoment_iteratedDiff_nonneg
#print axioms GppHausdorffFinite.finiteLayer_one_not_sufficient
#print axioms GppHausdorffFinite.finiteLayer_not_sufficient
