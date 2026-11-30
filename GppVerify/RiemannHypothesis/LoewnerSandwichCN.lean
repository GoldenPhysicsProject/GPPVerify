/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from the GPT/D2 note §3)
-/
import GppVerify.RiemannHypothesis.ResolventBounds

/-!
# The two-sided bound `c_N ‖g‖² ≤ ‖C_N g‖² ≤ t_N ‖g‖²` for the concrete `C_N` (D2 note §3, piece i-d)

The note's constants are
`c_N = Σ_{p ≤ N} log p · (1 − p^{−1/2})/(1 + p^{−1/2})` and `t_N = Σ_{p ≤ N} log p · (1 + p^{−1/2})/(1 − p^{−1/2})`.

`ResolventBounds` already carries, for the in-tree prime map `C_N` (`TwoSpaceForm.CN`), the per-prime
resolvent bounds in both directions including `p = 2` (`sq_le_phiNormSq`, `phiNormSq_le`) and the upper
bound `‖C_N g‖² ≤ t_N ‖g‖²` with `t_N = tN0` (`normSq_CN_le`, `tN0_eq`). This file adds the matching
**lower bound** and bundles the sandwich:

* `cN` and `cN_eq`: `c_N` of the note, and `c_N = Σ log p (1 − p^{−1})/(1 + q_p)²`;
* `cN_pos` (`N ≥ 2`), `cN_le_tN0`;
* `normSq_CN_ge`: `c_N ‖g‖² ≤ ‖C_N g‖²`;
* `loewner_sandwich_CN`: `c_N ‖g‖² ≤ ‖C_N g‖² ≤ t_N ‖g‖²`.

This is the operator inequality `c_N I ≤ C_N* C_N ≤ t_N I` on test functions. Read in the `B`-energy
picture (`f = B^{-1/2} u`, `‖f‖²_{L²} = ⟨u, B⁻¹ u⟩`) it is `c_N B⁻¹ ≤ K_{L,N} ≤ t_N B⁻¹`; the min–max
consequence for the eigenvalues of `K` is a separate piece. No zero of `ζ`.
-/

open MeasureTheory
open GppArithmeticReflection
open scoped ContDiff

noncomputable section

namespace GppShiftPresentation

/-- `c_N = Σ_{p ≤ N} log p · (1 − p^{−1/2})/(1 + p^{−1/2})`. -/
def cN (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, Real.log p * ((1 - qOf p) / (1 + qOf p))

/-- `(1 − p^{−1})/(1 + q)² = (1 − q)/(1 + q)`. -/
theorem cN_eq (N : ℕ) :
    cN N = ∑ p ∈ primesUpTo N, Real.log p * (1 - 1 / (p : ℝ)) / (1 + qOf p) ^ 2 := by
  unfold cN
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hq0 := qOf_pos hp2
  have hne : (1 + qOf p) ≠ 0 := by linarith
  have h2 : 1 - 1 / (p : ℝ) = (1 - qOf p) * (1 + qOf p) := by
    rw [← qOf_sq hp2]; ring
  rw [h2]
  field_simp

theorem cN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cN N := by
  unfold cN
  have hne : (primesUpTo N).Nonempty := ⟨2, by
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩⟩
  refine Finset.sum_pos (fun p hp => ?_) hne
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hq0 := qOf_pos hp2
  have hq1 := qOf_lt_one hp2
  have : 0 < (1 - qOf p) / (1 + qOf p) := div_pos (by linarith) (by linarith)
  positivity

theorem cN_le_tN0 (N : ℕ) : cN N ≤ tN0 N := by
  rw [tN0_eq]
  unfold cN
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hq0 := qOf_pos hp2
  have hq1 := qOf_lt_one hp2
  apply mul_le_mul_of_nonneg_left _ hlog
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The lower bound:** `c_N ‖g‖² ≤ ‖C_N g‖²`. -/
theorem normSq_CN_ge (N : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    cN N * autocorr g 0 ≤ ‖CN N hg hc‖ ^ 2 := by
  rw [normSq_CN, cN_eq]
  unfold shiftGramSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hq : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1.le
    linarith
  have hq0 := qOf_pos hp2
  have h := sq_le_phiNormSq hp2 hg hc
  have hpos : 0 < (1 + qOf p) ^ 2 := by positivity
  calc Real.log p * (1 - 1 / (p : ℝ)) / (1 + qOf p) ^ 2 * autocorr g 0
      = Real.log p * (1 - 1 / (p : ℝ)) * (autocorr g 0 / (1 + qOf p) ^ 2) := by ring
    _ ≤ Real.log p * (1 - 1 / (p : ℝ)) * phiNormSq p g := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlog hq)
        rw [div_le_iff₀ hpos]
        linarith

/-- **The Loewner sandwich on test functions:** `c_N ‖g‖² ≤ ‖C_N g‖² ≤ t_N ‖g‖²`, with `c_N`, `t_N` the
note's constants (`t_N = tN0 N`). -/
theorem loewner_sandwich_CN (N : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    cN N * autocorr g 0 ≤ ‖CN N hg.continuous hc‖ ^ 2 ∧
      ‖CN N hg.continuous hc‖ ^ 2 ≤ tN0 N * autocorr g 0 :=
  ⟨normSq_CN_ge N hg.continuous hc, normSq_CN_le N hg hc⟩

end GppShiftPresentation

#print axioms GppShiftPresentation.cN_pos
#print axioms GppShiftPresentation.cN_le_tN0
#print axioms GppShiftPresentation.normSq_CN_ge
#print axioms GppShiftPresentation.loewner_sandwich_CN
