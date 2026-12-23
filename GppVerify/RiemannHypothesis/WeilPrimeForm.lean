/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.WeilArchForm
import GppVerify.RiemannHypothesis.CommStabLag
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity

/-!
# The prime form of a real test function in `L²(ℝ)`

For a real test function `f` with `f = 0` outside `[−L/2, L/2]` and `M` with no prime in `(M, e^L)`
(`NoPrimeGap M L`; in particular `M ≥ ⌊e^L⌋`), the quadratic form
of the bounded prime operator is the prime side of the explicit formula for `g = f ⋆ f̃`:
`⟪f, P_M^{lag} f⟫ = primeSide g`, where `primeSide g = Σ_n Λ(n)/√n (g(log n) + g(−log n))`
(`GppWeilLadder.primeSide`).

* `sum_vonMangoldt_eq_primePow`: for `h` vanishing beyond `M`,
  `Σ_{n ≤ M} Λ(n) h(n) = Σ_{p ≤ M} Σ_{k < M} log p · h(p^{k+1})`.
* `inner_shift_schw`: `⟪f, τ_t f⟫ = g(t)` with `g = autocorr f`.
-/

open scoped ContDiff InnerProductSpace
open MeasureTheory GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppCommStabLag
  GppMeyerSpectralWeil GppWeilArchForm GppArithmeticReflection ArithmeticFunction

noncomputable section

namespace GppWeilPrimeForm

/-- **Prime-power regrouping.** A function `h` on `ℕ` vanishing beyond `M` satisfies
`Σ_{n ≤ M} Λ(n) h(n) = Σ_{p ≤ M prime} Σ_{k < M} log p · h(p^{k+1})`. -/
theorem sum_vonMangoldt_eq_primePow (h : ℕ → ℝ) (M : ℕ) (hh : ∀ n, M < n → h n = 0) :
    ∑ n ∈ Finset.range (M + 1), Λ n * h n =
      ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ∑ k ∈ Finset.range M,
        Real.log p * h (p ^ (k + 1)) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 ^ (x.2 + 1)) ?_ ?_ ?_ ?_
  · intro x hx hne
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    have : h (x.1 ^ (x.2 + 1)) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hle : x.1 ^ (x.2 + 1) ≤ M := by
      by_contra hlt
      exact this (hh _ (not_le.mp hlt))
    simp only [Finset.mem_range]
    omega
  · intro x hx _ y hy _ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx hy
    obtain ⟨⟨_, hxp⟩, _⟩ := hx
    obtain ⟨⟨_, hyp⟩, _⟩ := hy
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj hxp hyp hxy
    exact Prod.ext h1 h2
  · intro n hn hne
    simp only [Finset.mem_range] at hn
    have hΛ : Λ n ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have hpp : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hle : p ^ (j + 1) ≤ M := Nat.lt_succ_iff.mp hn
    refine ⟨(p, j), ?_, ?_, rfl⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, hp⟩, ?_⟩
      · have : p ≤ p ^ (j + 1) := Nat.le_self_pow (by omega) p
        omega
      · have : j + 1 < p ^ (j + 1) := Nat.lt_pow_self hp.one_lt
        omega
    · show Real.log p * h (p ^ (j + 1)) ≠ 0
      have hv : Λ (p ^ (j + 1)) = Real.log p := by
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
      rw [hv] at hne
      exact hne
  · intro x hx hne
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨_, hxp⟩, _⟩ := hx
    show Real.log x.1 * h (x.1 ^ (x.2 + 1)) = Λ (x.1 ^ (x.2 + 1)) * h (x.1 ^ (x.2 + 1))
    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hxp]

/-- The autocorrelation is even. -/
theorem autocorr_neg_eq (f : ℝ → ℝ) (t : ℝ) : autocorr f (-t) = autocorr f t := by
  unfold autocorr
  have h := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => f y * f (y + t)) t
  simp only [sub_add_cancel] at h
  simp only [sub_neg_eq_add]
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- **`⟪f, τ_t f⟫ = g(t)`** with `g = autocorr f`. -/
theorem inner_shift_schw {f : ℝ → ℝ} (hf : IsTestFunction f) (t : ℝ) :
    inner ℂ ((schw hf).toLp 2) (shift t ((schw hf).toLp 2)) = ((autocorr f t : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hφ : ∀ᵐ u : ℝ ∂volume, (((schw hf).toLp 2 : L2R) : ℝ → ℂ) u = schw hf u :=
    (schw hf).coeFn_toLp 2 volume
  have hφ' : ∀ᵐ u : ℝ ∂volume, (((schw hf).toLp 2 : L2R) : ℝ → ℂ) (u + t) = schw hf (u + t) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp hφ
  have e : ∀ᵐ u : ℝ ∂volume,
      inner ℂ ((((schw hf).toLp 2 : L2R) : ℝ → ℂ) u)
        ((shift t ((schw hf).toLp 2) : L2R) u) = (((f u * f (u + t) : ℝ)) : ℂ) := by
    filter_upwards [hφ, hφ', shift_ae t ((schw hf).toLp 2)] with u e1 e2 e3
    rw [e3, e1, e2]
    simp only [RCLike.inner_apply, schw_apply, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae e, integral_complex_ofReal (f := fun u => f u * f (u + t)),
    ← autocorr_neg_eq]
  congr 1
  unfold autocorr
  simp only [sub_neg_eq_add]

/-- `p^{k+1} ≥ M + 1` for `k ≥ M` and `p ≥ 2`. -/
theorem le_pow_of_ge {p M k : ℕ} (hp : 2 ≤ p) (hk : M ≤ k) : M + 1 ≤ p ^ (k + 1) := by
  have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp _
  omega

/-- **`⟪f, (R_p − I) f⟫` as a finite sum.** With `g = autocorr f` vanishing beyond `L < log (M+1)`,
`⟪f, (R_p − I) f⟫ = Σ_{k < M} p^{−(k+1)/2} g((k+1) log p)`. -/
theorem inner_R_sub_one_schw {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : L < Real.log (M + 1)) {p : ℕ+}
    (hp : 1 < (p : ℕ)) :
    inner ℂ ((schw hf).toLp 2) ((R p - 1) ((schw hf).toLp 2)) =
      ((∑ k ∈ Finset.range M,
        ((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * lg p) : ℝ) :
          ℝ) : ℂ) := by
  set ft : L2R := (schw hf).toLp 2 with hft
  have hs0 : HasSum (fun k : ℕ => (T p ^ (k + 1)) ft) ((R p - 1) ft) :=
    hasSum_R_sub_one_apply hp ft
  have hs : HasSum (fun k : ℕ => (innerSL ℂ ft) ((T p ^ (k + 1)) ft))
      ((innerSL ℂ ft) ((R p - 1) ft)) := (innerSL ℂ ft).hasSum hs0
  have hterm : ∀ k : ℕ, (innerSL ℂ ft) ((T p ^ (k + 1)) ft) =
      ((((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * lg p) :
        ℝ)) : ℂ) := by
    intro k
    rw [innerSL_apply_apply, inner_T_pow, hft, inner_shift_schw hf]
    push_cast
    ring
  simp only [hterm, innerSL_apply_apply] at hs
  have hvan : ∀ k ∉ Finset.range M, ((((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
      autocorr f (((k + 1 : ℕ) : ℝ) * lg p) : ℝ)) : ℂ) = 0 := by
    intro k hk
    have hkM : M ≤ k := by simpa [Finset.mem_range] using hk
    have hlarge : M + 1 ≤ (p : ℕ) ^ (k + 1) := le_pow_of_ge hp hkM
    have hlog : Real.log ((M : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) * lg p := by
      have h1 : (((M + 1 : ℕ) : ℝ)) ≤ ((((p : ℕ) ^ (k + 1) : ℕ)) : ℝ) := by exact_mod_cast hlarge
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow] at h2
      unfold lg
      push_cast at h2 ⊢
      linarith
    have hz : autocorr f (((k + 1 : ℕ) : ℝ) * lg p) = 0 := by
      refine autocorr_hasSupportIn hsupp _ ?_
      have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ) * lg p := by
        have := lg_pos hp
        positivity
      rw [abs_of_nonneg hpos]
      linarith
    rw [hz]
    simp
  have hfin : HasSum (fun k : ℕ => ((((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
      autocorr f (((k + 1 : ℕ) : ℝ) * lg p) : ℝ)) : ℂ))
      (∑ k ∈ Finset.range M, ((((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
      autocorr f (((k + 1 : ℕ) : ℝ) * lg p) : ℝ)) : ℂ)) := hasSum_sum_of_ne_finset_zero hvan
  rw [hs.unique hfin]
  push_cast
  rfl

theorem sum_primesUpTo {β : Type*} [AddCommMonoid β] (F : ℕ → β) (M : ℕ) :
    ∑ p ∈ primesUpTo M, F (p : ℕ) = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, F p := by
  have h := Finset.sum_subtype_eq_sum_filter (f := F) (p := fun n : ℕ => 0 < n)
    (s := (Finset.range (M + 1)).filter Nat.Prime)
  have h2 : ((Finset.range (M + 1)).filter Nat.Prime).filter (fun n : ℕ => 0 < n) =
      (Finset.range (M + 1)).filter Nat.Prime :=
    Finset.filter_true_of_mem fun n hn => (Finset.mem_filter.mp hn).2.pos
  rw [h2] at h
  exact h

/-- The real number `r_M(f) = Σ_{p ≤ M} log p · Σ_{k<M} p^{−(k+1)/2} g((k+1) log p)`. -/
def rM (f : ℝ → ℝ) (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p * ∑ k ∈ Finset.range M,
    (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p)

/-- `⟪f, A_M f⟫ = r_M(f)`. -/
theorem inner_AM_schw {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : L < Real.log (M + 1)) :
    inner ℂ ((schw hf).toLp 2) (AM M ((schw hf).toLp 2)) = ((rM f M : ℝ) : ℂ) := by
  set ft : L2R := (schw hf).toLp 2 with hft
  unfold AM
  rw [sum_apply, inner_sum]
  set F : ℕ → ℝ := fun n => Real.log n * ∑ k ∈ Finset.range M,
    (((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * Real.log n) with hF
  have hterm : ∀ p ∈ primesUpTo M, inner ℂ ft (A p ft) = ((F (p : ℕ) : ℝ) : ℂ) := by
    intro p hp
    unfold A
    rw [_root_.smul_apply, inner_smul_right,
      inner_R_sub_one_schw hf hsupp hM (one_lt_of_mem hp)]
    simp only [hF, lg]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, sum_primesUpTo F M]
  rfl

/-- `⟪f, P_M^{lag} f⟫ = 2 r_M(f)`. -/
theorem inner_PM_schw {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : L < Real.log (M + 1)) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) = ((2 * rM f M : ℝ) : ℂ) := by
  set ft : L2R := (schw hf).toLp 2 with hft
  have h1 := inner_AM_schw hf hsupp hM
  rw [← hft] at h1
  have h2 : inner ℂ (AM M ft) ft = ((rM f M : ℝ) : ℂ) := by
    have := inner_conj_symm (𝕜 := ℂ) ft (AM M ft)
    rw [h1] at this
    have h3 := congrArg (starRingEnd ℂ) this
    simpa using h3
  unfold PM
  rw [_root_.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, h1, h2]
  push_cast
  ring

theorem rpow_neg_half_pow (n k : ℕ) :
    (((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) = (Real.sqrt (((n ^ (k + 1) : ℕ) : ℝ)))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast (((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) (k + 1),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℕ) : ℝ) (k + 1),
    ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast
  ring

/-- **The prime form, floor hypothesis.** For a real test function `f` vanishing outside
`[−L/2, L/2]` and `M ≥ ⌊e^L⌋`: `⟪f, P_M^{lag} f⟫ = primeSide (autocorr f)`. This is the first proof; the
sharp hypothesis (`NoPrimeGap`) is `inner_PM_eq_primeSide` below, and this is its corollary
`inner_PM_eq_primeSide_of_floor`. -/
theorem inner_PM_eq_primeSide_floor {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : ⌊Real.exp L⌋₊ ≤ M) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) := by
  have hlt : L < Real.log ((M : ℝ) + 1) := by
    have h1 : Real.exp L < (M : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Real.exp L)
      have h2 : ((⌊Real.exp L⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h1
  have hN : L < Real.log ((M : ℝ) + 1) := hlt
  rw [inner_PM_schw hf hsupp hlt]
  congr 1
  rw [GppWeilLadder.primeSide_eq_truncation (autocorr_hasSupportIn hsupp) hN]
  set h : ℕ → ℝ := fun n => 2 * (autocorr f (Real.log n) / Real.sqrt n) with hh
  have hvan : ∀ n, M < n → h n = 0 := by
    intro n hn
    have hn' : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : L < Real.log (n : ℝ) := lt_of_lt_of_le hlt (Real.log_le_log (by positivity) hn')
    have hz : autocorr f (Real.log n) = 0 := by
      refine autocorr_hasSupportIn hsupp _ ?_
      rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact hlog
    simp only [hh, hz, zero_div, mul_zero]
  have hreg := sum_vonMangoldt_eq_primePow h M hvan
  have e1 : ∀ n ∈ Finset.range (M + 1),
      Λ n / Real.sqrt n * (autocorr f (Real.log n) + autocorr f (-Real.log n)) = Λ n * h n := by
    intro n _
    rw [autocorr_neg_eq]
    simp only [hh]
    ring
  rw [Finset.sum_congr rfl e1, hreg, rM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rpow_neg_half_pow p k]
  simp only [hh]
  have hlog : Real.log (((p ^ (k + 1) : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog]
  ring

/-! ### The sharp hypothesis: no prime strictly between `M` and `e^L`

`⌊e^L⌋ ≤ M` is sufficient but not necessary for the prime form. What the identity needs is that every
prime above `M` is invisible to the window: `e^L ≤ p`. The endpoint `p = e^L` is allowed because the
atom at lag `log p = L` meets `autocorr f` where it vanishes: `f` and `f(· − L)` have supports
`[−L/2, L/2]` and `[L/2, 3L/2]`, which meet in one point. -/

/-- **No prime in `(M, e^L)`:** every prime above `M` is at least `e^L`. -/
def NoPrimeGap (M : ℕ) (L : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → M < p → Real.exp L ≤ (p : ℝ)

/-- The floor hypothesis implies the sharp one. -/
theorem noPrimeGap_of_floor_le {M : ℕ} {L : ℝ} (hM : ⌊Real.exp L⌋₊ ≤ M) : NoPrimeGap M L := by
  intro p _ hp
  have h1 : Real.exp L < (⌊Real.exp L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊Real.exp L⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (hM.trans_lt hp)
  linarith

/-- **The endpoint is a strict extension.** At `L = log 2`, `M = 0` the sharp hypothesis holds
(every prime is `≥ 2 = e^L`) while the floor hypothesis fails (`⌊e^L⌋ = 2 > 0`). -/
theorem noPrimeGap_zero_log_two :
    NoPrimeGap 0 (Real.log 2) ∧ ¬ ⌊Real.exp (Real.log 2)⌋₊ ≤ 0 := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  refine ⟨fun p hp _ => ?_, ?_⟩
  · rw [h2]; exact_mod_cast hp.two_le
  · rw [h2]; norm_num

/-- **Endpoint vanishing.** If `f` vanishes outside `[−L/2, L/2]` then `autocorr f x = 0` for all
`|x| ≥ L`, including the endpoint `|x| = L` (the integrand is nonzero at most at `y = x/2`). -/
theorem autocorr_eq_zero_of_le_abs {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {x : ℝ} (hx : L ≤ |x|) : autocorr f x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact autocorr_hasSupportIn hsupp x hlt
  · unfold autocorr
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    have hsub : {y : ℝ | ¬ (f y * f (y - x) = 0)} ⊆ {x / 2} := by
      intro y hy
      have hy' : ¬ (f y * f (y - x) = 0) := hy
      have h1 : |y| ≤ L / 2 := by
        by_contra hc; exact hy' (by rw [hsupp y (not_le.mp hc), zero_mul])
      have h2 : |y - x| ≤ L / 2 := by
        by_contra hc; exact hy' (by rw [hsupp (y - x) (not_le.mp hc), mul_zero])
      rw [abs_le] at h1 h2
      have hL : 0 ≤ L := by have := abs_nonneg x; linarith
      rcases abs_cases x with ⟨hx1, _⟩ | ⟨hx1, _⟩
      · rw [hx1] at heq
        show y = x / 2
        linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [hx1] at heq
        show y = x / 2
        linarith [h1.1, h1.2, h2.1, h2.2]
    have hnull : MeasureTheory.volume {y : ℝ | ¬ (f y * f (y - x) = 0)} = 0 :=
      MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton _)
    exact (MeasureTheory.ae_iff.mpr hnull)

/-- A prime `p` with `e^L ≤ p` contributes nothing to `⟪f, A_p f⟫` (all of its lags are `≥ L`). -/
theorem inner_A_eq_zero_of_exp_le {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {K : ℕ} (hK : L < Real.log (K + 1)) {p : ℕ+}
    (hp : 1 < (p : ℕ)) (hpL : Real.exp L ≤ ((p : ℕ) : ℝ)) :
    inner ℂ ((schw hf).toLp 2) (A p ((schw hf).toLp 2)) = 0 := by
  unfold A
  rw [_root_.smul_apply, inner_smul_right, inner_R_sub_one_schw hf hsupp hK hp]
  have hLp : L ≤ lg p := by
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.pos
    exact (Real.le_log_iff_exp_le hpos).mpr hpL
  have hz : ∀ k ∈ Finset.range K,
      (((((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * lg p) : ℝ)) =
        0 := by
    intro k _
    have hlg : 0 ≤ lg p := le_trans (le_of_lt (lt_of_le_of_lt (le_refl _) (by
      have := lg_pos hp; exact this))) le_rfl
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hge : L ≤ |((k + 1 : ℕ) : ℝ) * lg p| := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    rw [autocorr_eq_zero_of_le_abs hsupp hge, mul_zero]
  rw [Finset.sum_eq_zero hz]
  simp

/-- `⟪f, A_M f⟫` does not change when `M` is raised to `M₀` past primes that are all `≥ e^L`. -/
theorem inner_AM_eq_of_noPrimeGap {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M M₀ : ℕ} (hMM₀ : M ≤ M₀)
    (hM₀ : L < Real.log (M₀ + 1)) (hgap : NoPrimeGap M L) :
    inner ℂ ((schw hf).toLp 2) (AM M₀ ((schw hf).toLp 2)) =
      inner ℂ ((schw hf).toLp 2) (AM M ((schw hf).toLp 2)) := by
  have hAM : AM M₀ = (∑ p ∈ primesUpTo M₀ \ primesUpTo M, A p) + AM M := by
    unfold AM
    rw [Finset.sum_sdiff (primesUpTo_mono hMM₀)]
  have hz : inner ℂ ((schw hf).toLp 2) ((∑ p ∈ primesUpTo M₀ \ primesUpTo M, A p)
      ((schw hf).toLp 2)) = 0 := by
    rw [sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo] at hp
    have hMp : M < (p : ℕ) := by
      by_contra hc; exact hp.2 ⟨hp.1.1, not_lt.mp hc⟩
    exact inner_A_eq_zero_of_exp_le hf hsupp hM₀ hp.1.1.one_lt (hgap _ hp.1.1 hMp)
  rw [hAM, _root_.add_apply, inner_add_right, hz, zero_add]

/-- **The prime form, sharp hypothesis.** For a real test function `f` vanishing outside
`[−L/2, L/2]` and `M` with no prime in `(M, e^L)` (`NoPrimeGap M L`; the endpoint `p = e^L` is
allowed): `⟪f, P_M^{lag} f⟫ = primeSide (autocorr f)`. -/
theorem inner_PM_eq_primeSide {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hgap : NoPrimeGap M L) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) := by
  set M₀ : ℕ := max M ⌊Real.exp L⌋₊ with hM₀def
  have hfl : ⌊Real.exp L⌋₊ ≤ M₀ := le_max_right _ _
  have hMM₀ : M ≤ M₀ := le_max_left _ _
  have hlt : L < Real.log ((M₀ : ℝ) + 1) := by
    have h1 : Real.exp L < (M₀ : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Real.exp L)
      have h2 : ((⌊Real.exp L⌋₊ : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hfl
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h1
  have hAM := inner_AM_eq_of_noPrimeGap hf hsupp hMM₀ hlt hgap
  have hPM : inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      inner ℂ ((schw hf).toLp 2) (PM M₀ ((schw hf).toLp 2)) := by
    unfold PM
    rw [_root_.add_apply, _root_.add_apply, inner_add_right, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    have e1 : inner ℂ (AM M ((schw hf).toLp 2)) ((schw hf).toLp 2) =
        (starRingEnd ℂ) (inner ℂ ((schw hf).toLp 2) (AM M ((schw hf).toLp 2))) :=
      (inner_conj_symm _ _).symm
    have e0 : inner ℂ (AM M₀ ((schw hf).toLp 2)) ((schw hf).toLp 2) =
        (starRingEnd ℂ) (inner ℂ ((schw hf).toLp 2) (AM M₀ ((schw hf).toLp 2))) :=
      (inner_conj_symm _ _).symm
    rw [e1, e0, hAM]
  rw [hPM]
  exact inner_PM_eq_primeSide_floor hf hsupp hfl

/-- The floor-hypothesis form, kept as a corollary of the sharp one. -/
theorem inner_PM_eq_primeSide_of_floor {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : ⌊Real.exp L⌋₊ ≤ M) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) :=
  inner_PM_eq_primeSide hf hsupp (noPrimeGap_of_floor_le hM)

end GppWeilPrimeForm
