/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.IdeleQ
import Mathlib.Tactic

/-!
# K trace-class route, kernel steps

Stub `open_K_trace_class` route: bounded kernel on
compact probability `K¹` has finite square integral
(`kernel_sq_integral_le`), kernel operator pointwise
bound (`kernel_op_abs_le`), rank-one square kernel
positive (`rank_one_square_positive`), finite square
sum positive (`finite_square_sum_positive`), finite
trace bound (`finite_square_trace_le`), square
trace-class definition (`SquareTraceClass`) with
finite (`squareTraceClass_finite`) and geometric
(`squareTraceClass_geometric`) families, trace finite
(`squareTraceClass_trace_finite`).  Heuristic
reading: Hilbert-Schmidt finiteness and positivity
ingredients; trace-class assembly named obligation,
stub not closed.  Heuristic reading: shifted control
fails prime-lag matching earlier, at prime step.
-/

noncomputable section

namespace GppKTraceRoute

open MeasureTheory GppIdeleQ

/-- Kernel operator on K¹. -/
def kernelOp (k : (A1 ⧸ Qdiag) → (A1 ⧸ Qdiag) → ℝ)
    (f : (A1 ⧸ Qdiag) → ℝ) (x : A1 ⧸ Qdiag) : ℝ :=
  ∫ y, k x y * f y ∂haarK1

/-- Bounded kernel square integral finite bound. -/
theorem kernel_sq_integral_le
    {k : (A1 ⧸ Qdiag) → (A1 ⧸ Qdiag) → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hk : ∀ x y, |k x y| ≤ C)
    (_hmeas : ∀ x, AEStronglyMeasurable
      (fun y => (k x y) ^ 2) haarK1) :
    ∫ x, (∫ y, (k x y) ^ 2 ∂haarK1) ∂haarK1 ≤ C ^ 2 := by
  have hinner : ∀ x, (∫ y, (k x y) ^ 2 ∂haarK1) ≤
      C ^ 2 := by
    intro x
    calc (∫ y, (k x y) ^ 2 ∂haarK1)
        ≤ ∫ _y, C ^ 2 ∂haarK1 :=
          integral_mono_of_nonneg
            (ae_of_all _ fun y => sq_nonneg _)
            (integrable_const _)
            (ae_of_all _ fun y =>
              sq_le_sq' (neg_le_of_abs_le (hk x y))
                (le_of_abs_le (hk x y)))
      _ = C ^ 2 := by simp
  calc ∫ x, (∫ y, (k x y) ^ 2 ∂haarK1) ∂haarK1
      ≤ ∫ _x, C ^ 2 ∂haarK1 :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x =>
            integral_nonneg fun y => sq_nonneg _)
          (integrable_const _)
          (ae_of_all _ hinner)
    _ = C ^ 2 := by simp

/-- Kernel operator pointwise bound. -/
theorem kernel_op_abs_le
    {k : (A1 ⧸ Qdiag) → (A1 ⧸ Qdiag) → ℝ}
    {f : (A1 ⧸ Qdiag) → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hk : ∀ x y, |k x y| ≤ C)
    (hf : Integrable f haarK1) (x : A1 ⧸ Qdiag) :
    |kernelOp k f x| ≤
      C * ∫ y, |f y| ∂haarK1 := by
  unfold kernelOp
  calc |∫ y, k x y * f y ∂haarK1|
      ≤ ∫ y, |k x y * f y| ∂haarK1 := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun y => k x y * f y)
    _ ≤ ∫ y, C * |f y| ∂haarK1 :=
        integral_mono_of_nonneg
          (ae_of_all _ fun y => abs_nonneg _)
          (hf.norm.const_mul C)
          (ae_of_all _ fun y => by
            show |k x y * f y| ≤ C * |f y|
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (hk x y) (abs_nonneg _))
    _ = C * ∫ y, |f y| ∂haarK1 :=
        integral_const_mul C _


/-- Rank-one kernel operator factor. -/
theorem rank_one_kernelOp_eq
    (ψ f : (A1 ⧸ Qdiag) → ℝ) (x : A1 ⧸ Qdiag) :
    kernelOp (fun x y => ψ x * ψ y) f x =
      ψ x * ∫ y, ψ y * f y ∂haarK1 := by
  unfold kernelOp
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- Rank-one square kernel positive. -/
theorem rank_one_square_positive
    {ψ f : (A1 ⧸ Qdiag) → ℝ}
    (_hψf : Integrable (fun y => ψ y * f y) haarK1)
    (_hfψ : Integrable
      (fun x => f x * (ψ x *
        ∫ y, ψ y * f y ∂haarK1)) haarK1) :
    0 ≤ ∫ x, f x * kernelOp
      (fun x y => ψ x * ψ y) f x ∂haarK1 := by
  have hop : ∀ x, kernelOp (fun x y => ψ x * ψ y)
      f x = ψ x * ∫ y, ψ y * f y ∂haarK1 := by
    intro x
    unfold kernelOp
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  simp_rw [hop]
  have hfactor :
      (∫ x, f x * (ψ x *
        ∫ y, ψ y * f y ∂haarK1) ∂haarK1) =
      (∫ y, ψ y * f y ∂haarK1) ^ 2 := by
    rw [sq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  rw [hfactor]
  exact sq_nonneg _

/-- Finite square-kernel sum positive: finite-rank
approximation step, attempted build toward trace
class. -/
theorem finite_square_sum_positive
    {ι : Type*} (s : Finset ι)
    (ψ : ι → (A1 ⧸ Qdiag) → ℝ)
    (f : (A1 ⧸ Qdiag) → ℝ)
    (hψf : ∀ i ∈ s, Integrable
      (fun y => ψ i y * f y) haarK1)
    (hfψ : ∀ i ∈ s, Integrable
      (fun x => f x * (ψ i x *
        ∫ y, ψ i y * f y ∂haarK1)) haarK1)
    (_hsum : Integrable (fun x => ∑ i ∈ s,
      f x * kernelOp (fun x y => ψ i x * ψ i y)
        f x) haarK1) :
    0 ≤ ∫ x, (∑ i ∈ s, f x * kernelOp
      (fun x y => ψ i x * ψ i y) f x) ∂haarK1 := by
  rw [integral_finsetSum s
    (fun i hi => (hfψ i hi).congr
      (ae_of_all _ fun x => by
        rw [rank_one_kernelOp_eq]))]
  exact Finset.sum_nonneg fun i hi =>
    rank_one_square_positive (hψf i hi) (hfψ i hi)

/-- Finite square trace bound: sum of square
integrals bounded termwise. -/
theorem finite_square_trace_le
    {ι : Type*} (s : Finset ι)
    (ψ : ι → (A1 ⧸ Qdiag) → ℝ) {C : ℝ}
    (_hC : 0 ≤ C) (hψ : ∀ i ∈ s, ∀ x, |ψ i x| ≤ C)
    (_hmeas : ∀ i ∈ s, AEStronglyMeasurable
      (fun x => (ψ i x) ^ 2) haarK1) :
    ∑ i ∈ s, (∫ x, (ψ i x) ^ 2 ∂haarK1) ≤
      s.card * C ^ 2 := by
  calc ∑ i ∈ s, (∫ x, (ψ i x) ^ 2 ∂haarK1)
      ≤ ∑ _i ∈ s, C ^ 2 :=
        Finset.sum_le_sum fun i hi => by
          calc (∫ x, (ψ i x) ^ 2 ∂haarK1)
              ≤ ∫ _x, C ^ 2 ∂haarK1 :=
                integral_mono_of_nonneg
                  (ae_of_all _ fun x => sq_nonneg _)
                  (integrable_const _)
                  (ae_of_all _ fun x =>
                    sq_le_sq'
                      (neg_le_of_abs_le (hψ i hi x))
                      (le_of_abs_le (hψ i hi x)))
            _ = C ^ 2 := by simp
    _ = s.card * C ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]


/-- Positive trace-class square decomposition:
summable square energies.  Own definition, since
library has no Schatten API; stub replacement
candidate at exact scope. -/
def SquareTraceClass
    (ψ : ℕ → (A1 ⧸ Qdiag) → ℝ) : Prop :=
  Summable fun n =>
    ∫ x, (ψ n x) ^ 2 ∂haarK1

/-- Finite square family trace class. -/
theorem squareTraceClass_finite
    (ψ : ℕ → (A1 ⧸ Qdiag) → ℝ) (N : ℕ)
    (hψ : ∀ n, N ≤ n → ψ n = 0) :
    SquareTraceClass ψ := by
  unfold SquareTraceClass
  refine summable_of_ne_finset_zero
    (s := Finset.range N) ?_
  intro n hn
  rw [Finset.mem_range] at hn
  push Not at hn
  rw [hψ n hn]
  simp

/-- Geometric square energies trace class. -/
theorem squareTraceClass_geometric
    (ψ : ℕ → (A1 ⧸ Qdiag) → ℝ) {C r : ℝ}
    (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hψ : ∀ n x, |ψ n x| ≤ C * r ^ n)
    (_hmeas : ∀ n, AEStronglyMeasurable
      (fun x => (ψ n x) ^ 2) haarK1) :
    SquareTraceClass ψ := by
  have hr2_nonneg : 0 ≤ r ^ 2 := by
    rw [pow_two]; exact mul_nonneg hr0 hr0
  have hr2_lt : r ^ 2 < 1 := by
    rw [pow_two]; nlinarith [hr0, hr1]
  unfold SquareTraceClass
  refine Summable.of_nonneg_of_le
    (fun n => integral_nonneg fun x => sq_nonneg _)
    (fun n => ?_)
    (Summable.mul_left (C ^ 2)
      (summable_geometric_of_lt_one
        hr2_nonneg hr2_lt))
  calc (∫ x, (ψ n x) ^ 2 ∂haarK1)
      ≤ ∫ _x, (C * r ^ n) ^ 2 ∂haarK1 :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x => sq_nonneg _)
          (integrable_const _)
          (ae_of_all _ fun x =>
            sq_le_sq'
              (neg_le_of_abs_le (hψ n x))
              (le_of_abs_le (hψ n x)))
    _ = C ^ 2 * (r ^ 2) ^ n := by
        rw [integral_const]
        simp [Measure.real, smul_eq_mul, mul_pow,
          ← pow_mul, mul_comm n 2]

/-- Trace finite from square decomposition. -/
theorem squareTraceClass_trace_finite
    {ψ : ℕ → (A1 ⧸ Qdiag) → ℝ}
    (h : SquareTraceClass ψ) :
    ∃ T : ℝ, 0 ≤ T ∧
      HasSum (fun n =>
        ∫ x, (ψ n x) ^ 2 ∂haarK1) T :=
  ⟨∑' n, ∫ x, (ψ n x) ^ 2 ∂haarK1,
    tsum_nonneg fun _n =>
      integral_nonneg fun _x => sq_nonneg _,
    h.hasSum⟩


end GppKTraceRoute

end

#print axioms GppKTraceRoute.kernel_sq_integral_le
#print axioms GppKTraceRoute.kernel_op_abs_le
#print axioms GppKTraceRoute.rank_one_kernelOp_eq
#print axioms GppKTraceRoute.rank_one_square_positive
#print axioms GppKTraceRoute.finite_square_sum_positive
#print axioms GppKTraceRoute.finite_square_trace_le
#print axioms GppKTraceRoute.squareTraceClass_finite
#print axioms GppKTraceRoute.squareTraceClass_geometric
#print axioms GppKTraceRoute.squareTraceClass_trace_finite
