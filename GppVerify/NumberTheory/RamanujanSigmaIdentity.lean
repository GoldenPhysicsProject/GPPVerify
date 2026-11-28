/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code; target from Heart of the Cosmos / Grok,
GPPDiscovery5 `TARGET_EXCHANGE.md`)
-/
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Ramanujan's identity for `σ_{2iλ}` (Titchmarsh (1.3.3), specialized)

For real `λ` and `Re w > 1`:

  `∑ₙ |σ_{2iλ}(n)|² n^{-w} = ζ(w)² ζ(w+2iλ) ζ(w−2iλ) / ζ(2w)`,   `σ_a(n) = ∑_{d ∣ n} d^a`.

This file builds it from Mathlib's Euler-product API. Mathlib has `σ` only for natural exponents,
so the complex-exponent divisor sum `csigma` is defined here.
-/

open ArithmeticFunction Complex

noncomputable section

namespace GppRamanujan

/-- The complex-exponent divisor sum `σ_a(n) = ∑_{d ∣ n} d^a`. -/
def csigma (a : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d : ℂ) ^ a

/-- `n ↦ n^a` as an arithmetic function (`0 ↦ 0`). -/
def cpowAF (a : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ a, by simp⟩

theorem cpowAF_apply (a : ℂ) {n : ℕ} (hn : n ≠ 0) : cpowAF a n = (n : ℂ) ^ a := by
  simp [cpowAF, hn]

theorem isMultiplicative_cpowAF (a : ℂ) : (cpowAF a).IsMultiplicative := by
  refine ⟨by simp [cpowAF], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [cpowAF, hm]
  by_cases hn : n = 0
  · simp [cpowAF, hn]
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  simp only [cpowAF, ArithmeticFunction.coe_mk, hm, hn, hmn0, if_false]
  push_cast
  exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) a

/-- `σ_a = ζ * (n ↦ n^a)`. -/
theorem csigma_eq (a : ℂ) (n : ℕ) :
    csigma a n = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) * cpowAF a) n := by
  by_cases hn : n = 0
  · simp [csigma, hn]
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  unfold csigma
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [cpowAF_apply]
  exact (Nat.pos_of_mem_divisors hd).ne'

theorem csigma_multiplicative (a : ℂ) {m n : ℕ} (h : m.Coprime n) :
    csigma a (m * n) = csigma a m * csigma a n := by
  have hmul : (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) * cpowAF a).IsMultiplicative :=
    (isMultiplicative_zeta.natCast).mul (isMultiplicative_cpowAF a)
  rw [csigma_eq, csigma_eq, csigma_eq]
  exact hmul.map_mul_of_coprime h

/-- Prime powers: `σ_a(p^k) = ∑_{i ≤ k} (p^a)^i`. -/
theorem csigma_prime_pow (a : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    csigma a (p ^ k) = ∑ i ∈ Finset.range (k + 1), ((p : ℂ) ^ a) ^ i := by
  unfold csigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, mul_comm, Complex.cpow_mul_nat]


/-! ### The local Euler factor -/

/-- Partial geometric sum `∑_{i ≤ k} A^i`. -/
def gs (A : ℂ) (k : ℕ) : ℂ := ∑ i ∈ Finset.range (k + 1), A ^ i

theorem norm_gs_le {A : ℂ} (hA : ‖A‖ ≤ 1) (k : ℕ) : ‖gs A k‖ ≤ k + 1 := by
  unfold gs
  calc ‖∑ i ∈ Finset.range (k + 1), A ^ i‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖A ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA
    _ = k + 1 := by simp

/-- One-step recurrence `(1 - c x) ∑ u_k x^k = ∑ r_k x^k` for `u_{k+1} = c u_k + r_{k+1}`, `u_0 = r_0`. -/
theorem gen_rec {u r : ℕ → ℂ} {c x : ℂ} (hu : Summable fun k => u k * x ^ k)
    (hr : Summable fun k => r k * x ^ k) (h0 : u 0 = r 0)
    (hs : ∀ k, u (k + 1) = c * u k + r (k + 1)) :
    (1 - c * x) * ∑' k, u k * x ^ k = ∑' k, r k * x ^ k := by
  have hu1 : Summable fun k => u (k + 1) * x ^ (k + 1) := (summable_nat_add_iff (f := fun k => u k * x ^ k) 1).mpr hu
  have hr1 : Summable fun k => r (k + 1) * x ^ (k + 1) := (summable_nat_add_iff (f := fun k => r k * x ^ k) 1).mpr hr
  have e1 := hu.tsum_eq_zero_add
  have e2 := hr.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at e1 e2
  have hcu : Summable fun k => c * x * (u k * x ^ k) := hu.mul_left _
  have e3 : ∑' k, u (k + 1) * x ^ (k + 1) =
      c * x * ∑' k, u k * x ^ k + ∑' k, r (k + 1) * x ^ (k + 1) := by
    rw [← tsum_mul_left, ← Summable.tsum_add hcu hr1]
    refine tsum_congr fun k => ?_
    rw [hs k]; ring
  linear_combination e1 + e3 + h0 - e2

theorem one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this] at hz
  simp at hz

theorem summable_poly_geom {f : ℕ → ℂ} {x : ℂ} (hx : ‖x‖ < 1) {C : ℝ}
    (hf : ∀ k : ℕ, ‖f k‖ ≤ C * ((k : ℝ) + 1) ^ 2) : Summable fun k => f k * x ^ k := by
  have hr : ‖‖x‖‖ < 1 := by simpa using hx
  have a2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have a1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have a0 := summable_geometric_of_lt_one (norm_nonneg x) hx
  have h1 : Summable fun k : ℕ => C * (((k : ℝ) + 1) ^ 2 * ‖x‖ ^ k) := by
    refine (((a2.add (a1.mul_left 2)).add a0).mul_left C).congr fun k => ?_
    ring
  refine Summable.of_norm_bounded h1 fun k => ?_
  rw [norm_mul, norm_pow]
  calc ‖f k‖ * ‖x‖ ^ k ≤ C * ((k : ℝ) + 1) ^ 2 * ‖x‖ ^ k :=
        mul_le_mul_of_nonneg_right (hf k) (by positivity)
    _ = C * (((k : ℝ) + 1) ^ 2 * ‖x‖ ^ k) := by ring

/-- **The local Euler factor.** For `‖A‖, ‖B‖ ≤ 1` and `‖x‖ < 1`:
`∑ₖ (∑_{i≤k} Aⁱ)(∑_{j≤k} Bʲ) xᵏ = (1 − ABx²)/((1−x)(1−Ax)(1−Bx)(1−ABx))`. -/
theorem local_factor {A B x : ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hx : ‖x‖ < 1) :
    HasSum (fun k => gs A k * gs B k * x ^ k)
      ((1 - A * B * x ^ 2) / ((1 - x) * (1 - A * x) * (1 - B * x) * (1 - A * B * x))) := by
  have nAx : ‖A * x‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hA) hx
  have nBx : ‖B * x‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hB) hx
  have nABx : ‖A * B * x‖ < 1 := by
    rw [norm_mul, norm_mul]
    have : ‖A‖ * ‖B‖ ≤ 1 := mul_le_one₀ hA (norm_nonneg _) hB
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) this) hx
  have d1 := one_sub_ne_zero (z := x) hx
  have dA := one_sub_ne_zero nAx
  have dB := one_sub_ne_zero nBx
  have dW := one_sub_ne_zero nABx
  have gsA := fun k => norm_gs_le hA k
  have gsB := fun k => norm_gs_le hB k
  have sq1 : ∀ k : ℕ, ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := fun k => by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  -- the four sequences
  set W : ℕ → ℂ := fun k => (A * B) ^ k with hWdef
  set U : ℕ → ℂ := fun k => A ^ k * gs B k with hUdef
  set V : ℕ → ℂ := fun k => B ^ k * gs A k with hVdef
  set T : ℕ → ℂ := fun k => gs A k * gs B k with hTdef
  have gsA_succ : ∀ k, gs A (k + 1) = gs A k + A ^ (k + 1) := fun k => by
    simp [gs, Finset.sum_range_succ]
  have gsB_succ : ∀ k, gs B (k + 1) = gs B k + B ^ (k + 1) := fun k => by
    simp [gs, Finset.sum_range_succ]
  have nA : ∀ k : ℕ, ‖A ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA
  have nB : ∀ k : ℕ, ‖B ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB
  have bW : ∀ k : ℕ, ‖W k‖ ≤ 1 * ((k : ℝ) + 1) ^ 2 := fun k => by
    simp only [hWdef, norm_pow]
    have : ‖A * B‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hA (norm_nonneg _) hB
    have := pow_le_one₀ (norm_nonneg (A * B)) this (n := k)
    nlinarith [sq1 k, (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have bU : ∀ k : ℕ, ‖U k‖ ≤ 1 * ((k : ℝ) + 1) ^ 2 := fun k => by
    simp only [hUdef, norm_mul]
    calc ‖A ^ k‖ * ‖gs B k‖ ≤ 1 * ((k : ℝ) + 1) := mul_le_mul (nA k) (gsB k) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((k : ℝ) + 1) ^ 2 := by nlinarith [sq1 k]
  have bV : ∀ k : ℕ, ‖V k‖ ≤ 1 * ((k : ℝ) + 1) ^ 2 := fun k => by
    simp only [hVdef, norm_mul]
    calc ‖B ^ k‖ * ‖gs A k‖ ≤ 1 * ((k : ℝ) + 1) := mul_le_mul (nB k) (gsA k) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((k : ℝ) + 1) ^ 2 := by nlinarith [sq1 k]
  have bT : ∀ k : ℕ, ‖T k‖ ≤ 1 * ((k : ℝ) + 1) ^ 2 := fun k => by
    simp only [hTdef, norm_mul]
    calc ‖gs A k‖ * ‖gs B k‖ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
          mul_le_mul (gsA k) (gsB k) (norm_nonneg _) (by positivity)
      _ = 1 * ((k : ℝ) + 1) ^ 2 := by ring
  have sW := summable_poly_geom hx bW
  have sU := summable_poly_geom hx bU
  have sV := summable_poly_geom hx bV
  have sT := summable_poly_geom hx bT
  -- 𝒲
  have hW : ∑' k, W k * x ^ k = (1 - A * B * x)⁻¹ := by
    have : (fun k => W k * x ^ k) = fun k => (A * B * x) ^ k := by
      funext k; simp [hWdef, mul_pow]
    rw [this]; exact tsum_geometric_of_norm_lt_one nABx
  have E4 : (1 - A * B * x) * ∑' k, W k * x ^ k = 1 := by
    rw [hW]; exact mul_inv_cancel₀ dW
  -- 𝒰, 𝒱
  have E2 : (1 - A * x) * ∑' k, U k * x ^ k = ∑' k, W k * x ^ k :=
    gen_rec sU sW (by simp [hUdef, hWdef, gs]) fun k => by
      simp only [hUdef, hWdef, gsB_succ]; ring
  have E3 : (1 - B * x) * ∑' k, V k * x ^ k = ∑' k, W k * x ^ k :=
    gen_rec sV sW (by simp [hVdef, hWdef, gs]) fun k => by
      simp only [hVdef, hWdef, gsA_succ]; ring
  -- 𝒯
  have sR : Summable fun k => (U k + V k - W k) * x ^ k := by
    have : (fun k => (U k + V k - W k) * x ^ k) = fun k => U k * x ^ k + V k * x ^ k - W k * x ^ k := by
      funext k; ring
    rw [this]; exact (sU.add sV).sub sW
  have hR : ∑' k, (U k + V k - W k) * x ^ k =
      ∑' k, U k * x ^ k + ∑' k, V k * x ^ k - ∑' k, W k * x ^ k := by
    have : (fun k => (U k + V k - W k) * x ^ k) = fun k => U k * x ^ k + V k * x ^ k - W k * x ^ k := by
      funext k; ring
    rw [this, Summable.tsum_sub (sU.add sV) sW, Summable.tsum_add sU sV]
  have E1 : (1 - 1 * x) * ∑' k, T k * x ^ k = ∑' k, (U k + V k - W k) * x ^ k :=
    gen_rec sT sR (by simp [hTdef, hUdef, hVdef, hWdef, gs]) fun k => by
      simp only [hTdef, hUdef, hVdef, hWdef, gsA_succ, gsB_succ]; ring
  rw [hR] at E1
  have key : (∑' k, T k * x ^ k) * ((1 - x) * (1 - A * x) * (1 - B * x) * (1 - A * B * x)) =
      1 - A * B * x ^ 2 := by
    linear_combination ((1 - A * x) * (1 - B * x) * (1 - A * B * x)) * E1 +
      ((1 - B * x) * (1 - A * B * x)) * E2 + ((1 - A * x) * (1 - A * B * x)) * E3 +
      ((1 - B * x) + (1 - A * x) - (1 - A * x) * (1 - B * x)) * E4
  have hden : (1 - x) * (1 - A * x) * (1 - B * x) * (1 - A * B * x) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero d1 dA) dB) dW
  have hval : ∑' k, T k * x ^ k =
      (1 - A * B * x ^ 2) / ((1 - x) * (1 - A * x) * (1 - B * x) * (1 - A * B * x)) :=
    (eq_div_iff hden).mpr key
  rw [← hval]
  exact sT.hasSum

/-! ### The majorant `d₄ = ζ*ζ*ζ*ζ` -/

/-- `HN m = ζ * ζ * ⋯ * ζ` (`m+1` factors). -/
def HN : ℕ → ArithmeticFunction ℕ
  | 0 => ArithmeticFunction.zeta
  | m + 1 => ArithmeticFunction.zeta * HN m

theorem HN_mult : ∀ m, (HN m).IsMultiplicative
  | 0 => isMultiplicative_zeta
  | m + 1 => isMultiplicative_zeta.mul (HN_mult m)

theorem HN_succ_prime_pow (m : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HN (m + 1) (p ^ k) = ∑ i ∈ Finset.range (k + 1), HN m (p ^ i) := by
  show (ArithmeticFunction.zeta * HN m) (p ^ k) = _
  rw [zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

theorem HN_zero_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : HN 0 (p ^ k) = 1 := by
  simp [HN, ArithmeticFunction.zeta_apply, hp.ne_zero]

theorem HN_one_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : HN 1 (p ^ k) = k + 1 := by
  rw [HN_succ_prime_pow 0 hp]
  simp [HN_zero_prime_pow hp]

theorem two_HN_two {p : ℕ} (hp : p.Prime) (k : ℕ) : 2 * HN 2 (p ^ k) = (k + 1) * (k + 2) := by
  induction k with
  | zero => simpa using (HN_mult 2).map_one
  | succ k ih =>
    rw [HN_succ_prime_pow 1 hp, Finset.sum_range_succ, ← HN_succ_prime_pow 1 hp, HN_one_prime_pow hp]
    nlinarith [ih]

theorem sq_le_HN_three {p : ℕ} (hp : p.Prime) (k : ℕ) : (k + 1) ^ 2 ≤ HN 3 (p ^ k) := by
  induction k with
  | zero => simp [(HN_mult 3).map_one]
  | succ k ih =>
    rw [HN_succ_prime_pow 2 hp, Finset.sum_range_succ, ← HN_succ_prime_pow 2 hp]
    have h2 := two_HN_two hp (k + 1)
    nlinarith [ih, h2, sq_nonneg k]

/-- Extend an inequality from prime powers to all `n` for nonnegative multiplicative functions. -/
theorem le_of_prime_pow {F G : ℕ → ℝ} (hF : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n)
    (hG : ∀ {m n : ℕ}, m.Coprime n → G (m * n) = G m * G n) (hF0 : ∀ n, 0 ≤ F n)
    (hG0 : ∀ n, 0 ≤ G n) (hF1 : F 1 = 1) (hG1 : G 1 = 1) (hFz : F 0 = 0)
    (hpp : ∀ {p : ℕ} (k : ℕ), p.Prime → F (p ^ k) ≤ G (p ^ k)) : ∀ n, F n ≤ G n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simpa [hFz] using hG0 0
  | one => simp [hF1, hG1]
  | prime_pow p k hp hk => exact hpp k hp
  | coprime a b ha hb hab iha ihb =>
    rw [hF hab, hG hab]
    exact mul_le_mul iha ihb (hF0 b) (hG0 a)

theorem lseriesSummable_HN (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((HN m n : ℕ) : ℂ)) s := by
  induction m with
  | zero =>
    have := LSeriesSummable_zeta_iff.mpr hs
    simpa [HN, ArithmeticFunction.zeta_apply] using this
  | succ m ih =>
    have hz : LSeriesSummable (fun n => (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℕ) : ℂ)) s := by
      have := LSeriesSummable_zeta_iff.mpr hs
      simpa [ArithmeticFunction.zeta_apply] using this
    have := ArithmeticFunction.LSeriesSummable_mul
      (f := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
      (g := ((HN m : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) (s := s)
      (by simpa using hz) (by simpa using ih)
    rw [← ArithmeticFunction.natCoe_mul] at this
    simpa [HN] using this

/-! ### The Dirichlet coefficients and their summability -/

/-- `σ_b` as an arithmetic function. -/
def csigmaAF (b : ℂ) : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) * cpowAF b

theorem csigmaAF_apply (b : ℂ) (n : ℕ) : csigmaAF b n = csigma b n := (csigma_eq b n).symm

theorem csigmaAF_mult (b : ℂ) : (csigmaAF b).IsMultiplicative :=
  (isMultiplicative_zeta.natCast).mul (isMultiplicative_cpowAF b)

/-- The coefficients `σ_a(n) σ_{-a}(n) n^{-w}`. -/
def fAF (a w : ℂ) : ArithmeticFunction ℂ :=
  ((csigmaAF a).pmul (csigmaAF (-a))).pmul (cpowAF (-w))

theorem fAF_mult (a w : ℂ) : (fAF a w).IsMultiplicative :=
  ((csigmaAF_mult a).pmul (csigmaAF_mult (-a))).pmul (isMultiplicative_cpowAF (-w))

theorem fAF_apply (a w : ℂ) (n : ℕ) :
    fAF a w n = csigma a n * csigma (-a) n * cpowAF (-w) n := by
  simp [fAF, ArithmeticFunction.pmul_apply, csigmaAF_apply]

theorem norm_csigma_prime_pow {a : ℂ} (ha : a.re = 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖csigma a (p ^ k)‖ ≤ k + 1 := by
  rw [csigma_prime_pow a hp k]
  exact norm_gs_le (A := (p : ℂ) ^ a) (by rw [norm_natCast_cpow_of_pos hp.pos]; simp [ha]) k

theorem csigma_zero (a : ℂ) : csigma a 0 = 0 := by simp [csigma]

theorem csigma_one (a : ℂ) : csigma a 1 = 1 := by simp [csigma]

/-- `‖σ_a σ_{-a}‖ ≤ d₄` for purely imaginary `a`. -/
theorem norm_csigma_mul_le {a : ℂ} (ha : a.re = 0) (n : ℕ) :
    ‖csigma a n‖ * ‖csigma (-a) n‖ ≤ (HN 3 n : ℝ) := by
  have ha' : (-a).re = 0 := by simp [ha]
  refine le_of_prime_pow (F := fun n => ‖csigma a n‖ * ‖csigma (-a) n‖)
    (G := fun n => (HN 3 n : ℝ)) ?_ ?_ (fun n => by positivity) (fun n => by positivity)
    (by simp [csigma_one]) (by simpa using (HN_mult 3).map_one) (by simp [csigma_zero]) ?_ n
  · intro m n h
    rw [csigma_multiplicative a h, csigma_multiplicative (-a) h, norm_mul, norm_mul]; ring
  · intro m n h
    rw [(HN_mult 3).map_mul_of_coprime h]; push_cast; rfl
  · intro p k hp
    calc ‖csigma a (p ^ k)‖ * ‖csigma (-a) (p ^ k)‖ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
          mul_le_mul (norm_csigma_prime_pow ha hp k) (norm_csigma_prime_pow ha' hp k)
            (norm_nonneg _) (by positivity)
      _ = ((k + 1) ^ 2 : ℕ) := by push_cast; ring
      _ ≤ (HN 3 (p ^ k) : ℝ) := by exact_mod_cast sq_le_HN_three hp k

theorem summable_norm_fAF {a : ℂ} (ha : a.re = 0) {w : ℂ} (hw : 1 < w.re) :
    Summable fun n => ‖fAF a w n‖ := by
  have hg : Summable fun n => ‖LSeries.term (fun n => ((HN 3 n : ℕ) : ℂ)) w n‖ :=
    summable_norm_iff.mpr (lseriesSummable_HN 3 hw)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, if_neg hn, fAF_apply, cpowAF_apply _ hn, norm_mul, norm_mul,
      Complex.cpow_neg, norm_inv, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp only [Complex.norm_natCast]
    rw [div_eq_mul_inv]
    gcongr
    exact norm_csigma_mul_le ha n

/-! ### Euler-product assembly -/

theorem fAF_prime_pow (a w : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fAF a w (p ^ e) =
      gs ((p : ℂ) ^ a) e * gs ((p : ℂ) ^ (-a)) e * ((p : ℂ) ^ (-w)) ^ e := by
  rw [fAF_apply, csigma_prime_pow a hp, csigma_prime_pow (-a) hp,
    cpowAF_apply _ (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    mul_comm (e : ℂ), Complex.cpow_mul_nat]
  rfl

theorem norm_prime_cpow_le {a : ℂ} (ha : a.re = 0) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ a‖ ≤ 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos]; simp [ha]

theorem norm_prime_cpow_lt {w : ℂ} (hw : 1 < w.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-w)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp; linarith)

/-- The Euler factor at a prime. -/
theorem local_euler {a w : ℂ} (ha : a.re = 0) (hw : 1 < w.re) {p : ℕ} (hp : p.Prime) :
    ∑' e, fAF a w (p ^ e) =
      ((1 - (p : ℂ) ^ (-w))⁻¹) ^ 2 * (1 - (p : ℂ) ^ (-(w + a)))⁻¹ * (1 - (p : ℂ) ^ (-(w - a)))⁻¹ *
        ((1 - (p : ℂ) ^ (-(2 * w)))⁻¹)⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha' : (-a).re = 0 := by simp [ha]
  set A : ℂ := (p : ℂ) ^ a with hAdef
  set B : ℂ := (p : ℂ) ^ (-a) with hBdef
  set x : ℂ := (p : ℂ) ^ (-w) with hxdef
  have hA : ‖A‖ ≤ 1 := norm_prime_cpow_le ha hp
  have hB : ‖B‖ ≤ 1 := norm_prime_cpow_le ha' hp
  have hx : ‖x‖ < 1 := norm_prime_cpow_lt hw hp
  have hAB : A * B = 1 := by
    rw [hAdef, hBdef, Complex.cpow_neg]
    exact mul_inv_cancel₀ (by rw [Ne, Complex.cpow_eq_zero_iff]; simp [hp0])
  have e1 : (p : ℂ) ^ (-(w + a)) = x * B := by
    rw [hxdef, hBdef, ← Complex.cpow_add _ _ hp0]; congr 1; ring
  have e2 : (p : ℂ) ^ (-(w - a)) = x * A := by
    rw [hxdef, hAdef, ← Complex.cpow_add _ _ hp0]; congr 1; ring
  have e3 : (p : ℂ) ^ (-(2 * w)) = x ^ 2 := by
    rw [hxdef, sq, ← Complex.cpow_add _ _ hp0]; congr 1; ring
  have hlf := local_factor hA hB hx
  have ht : ∑' e, fAF a w (p ^ e) =
      (1 - A * B * x ^ 2) / ((1 - x) * (1 - A * x) * (1 - B * x) * (1 - A * B * x)) := by
    simp_rw [fAF_prime_pow a w hp]
    exact hlf.tsum_eq
  have nAx : ‖A * x‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hA) hx
  have nBx : ‖B * x‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hB) hx
  have d1 := one_sub_ne_zero (z := x) hx
  have dA := one_sub_ne_zero nAx
  have dB := one_sub_ne_zero nBx
  have d2 : 1 - x ^ 2 ≠ 0 := by
    have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [this]
    refine mul_ne_zero d1 fun h => ?_
    have : x = -1 := by linear_combination h
    rw [this] at hx; simp at hx
  rw [ht, e1, e2, e3, hAB]
  field_simp

theorem ramanujan_fAF {a w : ℂ} (ha : a.re = 0) (hw : 1 < w.re) :
    HasSum (fun n : ℕ => fAF a w n)
      (riemannZeta w ^ 2 * riemannZeta (w + a) * riemannZeta (w - a) / riemannZeta (2 * w)) := by
  have hsum := summable_norm_fAF ha hw
  have hw2 : 1 < (2 * w).re := by simp; linarith
  have hwa : 1 < (w + a).re := by simpa [ha] using hw
  have hws : 1 < (w - a).re := by simpa [ha] using hw
  have hne : riemannZeta (2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw2
  have E1 := (fAF_mult a w).eulerProduct hsum
  have E2 := ((((riemannZeta_eulerProduct hw).pow 2).mul (riemannZeta_eulerProduct hwa)).mul
    (riemannZeta_eulerProduct hws)).mul ((riemannZeta_eulerProduct hw2).inv₀ hne)
  have hfin : ∀ N : ℕ, (∏ p ∈ N.primesBelow, ∑' e, fAF a w (p ^ e)) =
      (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-w))⁻¹) ^ 2 *
        (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(w + a)))⁻¹) *
        (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(w - a)))⁻¹) *
        (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(2 * w)))⁻¹)⁻¹ := by
    intro N
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact local_euler ha hw (Nat.prime_of_mem_primesBelow hp)
  have E1' : Filter.Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, ∑' e, fAF a w (p ^ e))
      Filter.atTop (nhds (∑' n, fAF a w n)) := E1
  have E2' := E2.congr (fun N => (hfin N).symm)
  have hval : ∑' n, fAF a w n =
      riemannZeta w ^ 2 * riemannZeta (w + a) * riemannZeta (w - a) / riemannZeta (2 * w) := by
    rw [tendsto_nhds_unique E1' E2', div_eq_mul_inv]
  rw [← hval]
  exact (Summable.of_norm hsum).hasSum

/-- **Ramanujan's identity (Titchmarsh (1.3.3), `a = 2iλ`, `b = −2iλ`)**, in the form
`∑ σ_a(n) σ_{-a}(n) n^{-w} = ζ(w)² ζ(w+a) ζ(w−a) / ζ(2w)` for purely imaginary `a`, `Re w > 1`. -/
theorem ramanujan_133 {a w : ℂ} (ha : a.re = 0) (hw : 1 < w.re) :
    HasSum (fun n : ℕ => csigma a n * csigma (-a) n * (n : ℂ) ^ (-w))
      (riemannZeta w ^ 2 * riemannZeta (w + a) * riemannZeta (w - a) / riemannZeta (2 * w)) := by
  have hfun : (fun n : ℕ => fAF a w n) =
      fun n : ℕ => csigma a n * csigma (-a) n * (n : ℂ) ^ (-w) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [csigma_zero]
    · rw [fAF_apply, cpowAF_apply _ hn]
  rw [← hfun]
  exact ramanujan_fAF ha hw

theorem csigma_neg_eq_conj {a : ℂ} (ha : a.re = 0) (n : ℕ) :
    csigma (-a) n = (starRingEnd ℂ) (csigma a n) := by
  have hc : (starRingEnd ℂ) a = -a := by
    apply Complex.ext <;> simp [ha]
  unfold csigma
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := Complex.cpow_conj (d : ℂ) a (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  have hd : (starRingEnd ℂ) (d : ℂ) = (d : ℂ) := Complex.conj_natCast d
  rw [hc, hd] at h
  exact h

/-- **Ramanujan's identity for `|σ_{2iλ}(n)|²`** (Titchmarsh (1.3.3) with `a = 2iλ`, `b = −2iλ`):
for real `λ` and `Re w > 1`,
`∑ₙ |σ_{2iλ}(n)|² n^{-w} = ζ(w)² ζ(w+2iλ) ζ(w−2iλ) / ζ(2w)`. -/
theorem ramanujan_133_norm_sq (lam : ℝ) {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => ((‖csigma (2 * lam * Complex.I) n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w))
      (riemannZeta w ^ 2 * riemannZeta (w + 2 * lam * Complex.I) *
        riemannZeta (w - 2 * lam * Complex.I) / riemannZeta (2 * w)) := by
  have ha : (2 * (lam : ℂ) * Complex.I).re = 0 := by simp
  have h := ramanujan_133 ha hw
  have hfun : (fun n : ℕ => csigma (2 * (lam : ℂ) * Complex.I) n * csigma (-(2 * (lam : ℂ) * Complex.I)) n *
      (n : ℂ) ^ (-w)) = fun n : ℕ => ((‖csigma (2 * lam * Complex.I) n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w) := by
    funext n
    rw [csigma_neg_eq_conj ha, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hfun] at h
  exact h

end GppRamanujan

#print axioms GppRamanujan.ramanujan_133
#print axioms GppRamanujan.ramanujan_133_norm_sq
