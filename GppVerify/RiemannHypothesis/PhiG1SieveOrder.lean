/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveKernel

/-!
# Theta-kernel Euler sieve, layer 3: monotone positivity

As quadratic forms, `K = K_1 ≥ K_2 ≥ … ≥ K_N ≥ |g₁⟩⟨g₁| ≥ 0`. Concretely, for every
`x ∈ H` the real number `Re⟪x, K_N x⟫ = ∑_{n coprime to P_N} |⟪g_n, x⟫|²` is nonnegative,
nonincreasing in `N`, and at least `|⟪g₁, x⟫|²` (the `n = 1` term).
-/

noncomputable section

namespace GppPhiG1SieveOrder

open GppPhiG1Gram GppPhiG1Operator GppPhiG1SieveAlgebra GppPhiG1SieveKernel Filter

/-- The sieve weight `c_n(N) = [gcd(P_N, n) = 1]`. -/
def cw (N : ℕ) (n : ℕ+) : ℝ := if Nat.Coprime (primorial N) (n : ℕ) then 1 else 0

theorem primorial_dvd' {N N' : ℕ} (h : N ≤ N') : primorial N ∣ primorial N' := by
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

theorem cw_nonneg (N : ℕ) (n : ℕ+) : 0 ≤ cw N n := by
  unfold cw
  split_ifs <;> norm_num

theorem cw_anti {N N' : ℕ} (h : N ≤ N') (n : ℕ+) : cw N' n ≤ cw N n := by
  unfold cw
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd (Nat.Coprime.coprime_dvd_left (primorial_dvd' h) h1) h2
  · norm_num
  · exact le_refl _

theorem cw_one (N : ℕ) : cw N 1 = 1 := by
  unfold cw
  split_ifs with h1
  · rfl
  · exact absurd (Nat.coprime_one_right _) h1

theorem summable_sq (y : L2seq) : Summable (fun n : ℕ+ => ‖y n‖ ^ 2) := by
  have := (lp.memℓp y).summable (p := 2) (by norm_num)
  simpa using this

theorem summable_cw (N : ℕ) (y : L2seq) : Summable (fun n : ℕ+ => cw N n * ‖y n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (cw_nonneg N n) (sq_nonneg _))
    (fun n => ?_) (summable_sq y)
  have : cw N n ≤ 1 := by unfold cw; split_ifs <;> norm_num
  nlinarith [sq_nonneg ‖y n‖]

/-- The form `Re⟪y, Q_N y⟫ = ∑ c_n(N) |y_n|²`. -/
theorem re_inner_Qsieve (N : ℕ) (y : L2seq) :
    (inner ℂ y (Qsieve N y)).re = ∑' n : ℕ+, cw N n * ‖y n‖ ^ 2 := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) y (Qsieve N y)).mapL Complex.reCLM
  have h2 := h.tsum_eq
  simp only [Complex.reCLM_apply] at h2
  rw [← h2]
  congr 1
  funext n
  rw [Qsieve_apply]
  unfold cw
  split_ifs
  · simp only [RCLike.inner_apply, one_mul]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  · simp

/-- `Re⟪x, K_N x⟫ = ∑_{n coprime to P_N} |⟪g_n, x⟫|²`. -/
theorem re_inner_Ksieve (N : ℕ) (x : H) :
    (inner ℂ x (Ksieve N x)).re = ∑' n : ℕ+, cw N n * ‖T x n‖ ^ 2 := by
  rw [Ksieve_eq]
  show (inner ℂ x (ContinuousLinearMap.adjoint T (Qsieve N (T x)))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact re_inner_Qsieve N (T x)

/-- Positivity: `0 ≤ Re⟪x, K_N x⟫`. -/
theorem Ksieve_form_nonneg (N : ℕ) (x : H) : 0 ≤ (inner ℂ x (Ksieve N x)).re := by
  rw [re_inner_Ksieve]
  exact tsum_nonneg fun n => mul_nonneg (cw_nonneg N n) (sq_nonneg _)

/-- Monotonicity: `K_{N'} ≤ K_N` as quadratic forms for `N ≤ N'`. -/
theorem Ksieve_form_anti {N N' : ℕ} (h : N ≤ N') (x : H) :
    (inner ℂ x (Ksieve N' x)).re ≤ (inner ℂ x (Ksieve N x)).re := by
  rw [re_inner_Ksieve, re_inner_Ksieve]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_cw N' (T x)) (summable_cw N (T x))
  exact mul_le_mul_of_nonneg_right (cw_anti h n) (sq_nonneg _)

/-- Lower bound by the vacuum: `|⟪g₁, x⟫|² ≤ Re⟪x, K_N x⟫`. -/
theorem Ksieve_form_ge_vacuum (N : ℕ) (x : H) :
    ‖inner ℂ (gL 1) x‖ ^ 2 ≤ (inner ℂ x (Ksieve N x)).re := by
  rw [re_inner_Ksieve]
  have h := (summable_cw N (T x)).le_tsum 1 (fun j _ => mul_nonneg (cw_nonneg N j) (sq_nonneg _))
  rw [cw_one, one_mul] at h
  exact h

end GppPhiG1SieveOrder
