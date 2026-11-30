/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from the GPT/D2 note §3)
-/
import GppVerify.RiemannHypothesis.HupMinMax
import GppVerify.RiemannHypothesis.LoewnerSandwichCN

/-!
# The form-level sandwich `c_N / μ_n ≤ λ_n ≤ t_N / μ_n` for the concrete `B_N` form

On the width-`L` test domain `D = testDomain L` take the three forms

* `k g = ‖C_N g‖²` (`kCN`),
* `q g = B_N(g)` (`BNform N g`),
* `N g = ‖g‖² = autocorr g 0`.

`loewner_sandwich_CN` gives `c_N ‖g‖² ≤ ‖C_N g‖² ≤ t_N ‖g‖²` with `c_N > 0` for `N ≥ 2`, and
`lam_sandwich` (M3) turns that into the two-sided bound on the R1 max–min value `λ_n = lam k q n`
in terms of the R1 min–max value `μ_n = mu q ‖·‖² n`:

  `c_N · μ_n⁻¹ ≤ λ_n ≤ t_N · μ_n⁻¹`        (with `∞⁻¹ = 0`).

**Three layers, each its own theorem.**

* `form_sandwich`: for `N ≥ 2` and `hq : ∀ g ≠ 0, 0 < B_N(g)` (stated in the theorem), the two-sided bound
  above; `lam_sandwich` takes `hq` as input.
* `BNform_pos_of_theta_kappa`: `θ(N) + κ_L > 0` gives `hq`, from `B_N(g) ≥ (θ(N) + κ_L)‖g‖²`
  (`BNform_ge`); `form_sandwich_of_theta_kappa` is the sandwich with `hq` discharged there.
* `exists_cutoff_theta_kappa_pos`: for fixed `L`, `κ_L` is a fixed real and `θ(N) ≥ k log 2` once `N` is
  at least the `k`-th prime, so some `N₀` has `θ(N) + κ_L > 0` for all `N ≥ N₀` (no prime-counting
  asymptotics). `form_sandwich_large_cutoff` is the sandwich for the concrete form at every
  cutoff `N ≥ N₀`, with `hq` proved.

For cutoffs `N < N₀`, `hq` is the hypothesis of `form_sandwich`. At a cutoff admissible for `L`
(`L < log(N + 1)`), `B_N(g) = Q(g) + ‖C_N g‖²` with `Q` the Weil form (`weilForm_regrouped`), so positivity
there is a consequence of the contraction `Q ≥ 0`. `μ_n` and `λ_n` are the min–max / max–min values over
subspaces of `D` (route R1); identification with the eigenvalues of the closed operator is route R2.
-/

open MeasureTheory GppMinMax GppHlow GppHup GppArithmeticReflection GppShiftPresentation
open scoped ENNReal

noncomputable section

namespace GppFormSandwich

variable {L : ℝ}

/-- `k g = ‖C_N g‖²` on the test domain. -/
def kCN (L : ℝ) (N : ℕ) (g : testDomain L) : ℝ :=
  ‖CN N (mem_testDomain.1 g.2).1.continuous (mem_testDomain.1 g.2).2.1‖ ^ 2

/-- **Form-level sandwich, conditional on `hq`.** For `N ≥ 2` and `B_N > 0` on `D∖0`,
`c_N μ_n⁻¹ ≤ λ_n ≤ t_N μ_n⁻¹`, where `μ_n = mu (B_N) (‖·‖²) n` and `λ_n = lam (‖C_N·‖²) (B_N) n`. -/
theorem form_sandwich {N : ℕ} (hN : 2 ≤ N)
    (hq : ∀ g : testDomain L, g ≠ 0 → 0 < BNform N g.1) (n : ℕ) :
    ENNReal.ofReal (cN N) *
        (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹
      ≤ lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ∧
    lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ≤
      ENNReal.ofReal (tN0 N) *
        (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹ :=
  lam_sandwich (𝕜 := ℝ) (cN_pos hN) ((cN_pos hN).trans_le (cN_le_tN0 N))
    (fun g _ => loewner_sandwich_CN N (mem_testDomain.1 g.2).1 (mem_testDomain.1 g.2).2.1) hq
    (fun _ hg => autocorr_pos L hg) n

/-- **Strict positivity of `B_N` on `D∖0` when `θ(N) + κ_L > 0`.** From `B_N(g) ≥ (θ(N) + κ_L) ‖g‖²`
and `‖g‖² > 0`. This discharges `hq` exactly in the regime `θ(N) + κ_L > 0`; for `θ(N) + κ_L ≤ 0`
this lower bound is no longer positive and strict positivity of `B_N` is not obtained here. -/
theorem BNform_pos_of_theta_kappa {N : ℕ} (hL : 0 ≤ L)
    (hθ : 0 < (∑ p ∈ primesUpTo N, Real.log p) + kappa L) (g : testDomain L) (hg : g ≠ 0) :
    0 < BNform N g.1 := by
  obtain ⟨hf, hc, hs⟩ := mem_testDomain.1 g.2
  exact lt_of_lt_of_le (mul_pos hθ (autocorr_pos L hg)) (BNform_ge hf hc hL hs N)

/-- **Form-level sandwich with `hq` discharged in the regime `θ(N) + κ_L > 0`.** -/
theorem form_sandwich_of_theta_kappa {N : ℕ} (hN : 2 ≤ N) (hL : 0 ≤ L)
    (hθ : 0 < (∑ p ∈ primesUpTo N, Real.log p) + kappa L) (n : ℕ) :
    ENNReal.ofReal (cN N) *
        (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹
      ≤ lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ∧
    lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ≤
      ENNReal.ofReal (tN0 N) *
        (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹ :=
  form_sandwich hN (BNform_pos_of_theta_kappa hL hθ) n

theorem card_primesUpTo_ge (k N : ℕ) (h : Nat.nth Nat.Prime k ≤ N) : k ≤ (primesUpTo N).card := by
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  rw [Nat.count_eq_card_filter_range] at hc
  rw [← hc]
  refine Finset.card_le_card fun x hx => ?_
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨Nat.lt_succ_of_lt (lt_of_lt_of_le hx.1 h), hx.2⟩

theorem theta_ge_card (N : ℕ) :
    ((primesUpTo N).card : ℝ) * Real.log 2 ≤ ∑ p ∈ primesUpTo N, Real.log p := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hp2)

/-- **For every width `L` there is a cutoff `N₀` with `θ(N) + κ_L > 0` for all `N ≥ N₀`.** `κ_L` is a
fixed real and `θ(N) ≥ k log 2` once `N` is at least the `k`-th prime (index from `0`); no prime-counting
asymptotics are used. -/
theorem exists_cutoff_theta_kappa_pos (L : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < (∑ p ∈ primesUpTo N, Real.log p) + kappa L := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (-kappa L / Real.log 2)
  refine ⟨Nat.nth Nat.Prime k, fun N hN => ?_⟩
  have h1 : (k : ℝ) ≤ (primesUpTo N).card := by exact_mod_cast card_primesUpTo_ge k N hN
  have h2 := theta_ge_card N
  have h3 : -kappa L < k * Real.log 2 := by
    rw [div_lt_iff₀ hl] at hk; exact hk
  nlinarith [mul_le_mul_of_nonneg_right h1 hl.le]


/-- **Form-level sandwich at every sufficiently large cutoff, with `hq` discharged.** For every width
`L ≥ 0` there is `N₀ ≥ 2` such that for every `N ≥ N₀` and every `n`,
`c_N μ_n⁻¹ ≤ λ_n ≤ t_N μ_n⁻¹` for the concrete `B_N` form on `testDomain L`. The hypothesis `hq` is
proved, not assumed: `θ(N) + κ_L > 0` for `N ≥ N₀` (`exists_cutoff_theta_kappa_pos`). -/
theorem form_sandwich_large_cutoff (hL : 0 ≤ L) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ,
      ENNReal.ofReal (cN N) *
          (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹
        ≤ lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ∧
      lam ℝ (kCN L N) (fun g : testDomain L => BNform N g.1) n ≤
        ENNReal.ofReal (tN0 N) *
          (mu ℝ (fun g : testDomain L => BNform N g.1) (fun g : testDomain L => autocorr g.1 0) n)⁻¹ := by
  obtain ⟨N₁, hN₁⟩ := exists_cutoff_theta_kappa_pos L
  refine ⟨max N₁ 2, le_max_right _ _, fun N hN n => ?_⟩
  exact form_sandwich_of_theta_kappa (le_trans (le_max_right _ _) hN) hL
    (hN₁ N (le_trans (le_max_left _ _) hN)) n

end GppFormSandwich

#print axioms GppFormSandwich.form_sandwich
#print axioms GppFormSandwich.exists_cutoff_theta_kappa_pos
#print axioms GppFormSandwich.form_sandwich_large_cutoff
#print axioms GppFormSandwich.BNform_pos_of_theta_kappa
#print axioms GppFormSandwich.form_sandwich_of_theta_kappa
