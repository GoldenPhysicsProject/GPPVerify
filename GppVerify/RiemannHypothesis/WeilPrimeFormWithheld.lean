/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.WeilPrimeForm
import GppVerify.RiemannHypothesis.ScattWeil

/-!
# The prime form for every cutoff `M`: the withheld-prime remainder

`GppWeilPrimeForm.inner_PM_eq_primeSide` identifies `⟪f, P_M^{lag} f⟫` with `primeSide g`
(`g = autocorr f`) when no prime lies in `(M, e^L)` (`NoPrimeGap M L`). Here `M` is arbitrary,
with no relation to `L`.

`R_p = Σ_{k ≥ 0} T_p^k` is the full Neumann series, so `P_M^{lag}` keeps **all** powers of every
prime `p ≤ M`; what `M` withholds is whole primes `p > M`. With `N` any natural number with
`L < log (N + 1)` (equivalently `⌊e^L⌋ ≤ N`):

* `inner_PM_eq_primeSide_sub_withheld`: for every `M`,
  `⟪f, P_M^{lag} f⟫ = primeSide g − 2 Σ_{p ≤ N, p prime, M < p} log p · Σ_{k < N} p^{−(k+1)/2} g((k+1) log p)`.
  The double sum is the finite set of prime-power lags `k log p < L`: terms with `k log p ≥ L`
  vanish by `autocorr_eq_zero_of_le_abs`, endpoint `k log p = L` included, so `<` and `≤` give the
  same sum. It is written inline; this file introduces no definition of it.
* `inner_arch_sub_PM_withheld`, in the `HasArch f_L2 k` form (`k = H_arch f`; the tree has no
  operator term for `H_arch` itself): `⟪f, k⟫ − ⟪f, P_M^{lag} f⟫ = (weilForm g − poleTerm g) + R`,
  `R` the same inline sum doubled.
* Consistency: `NoPrimeGap M L` makes the withheld sum zero termwise
  (`withheld_eq_zero_of_noPrimeGap`), recovering `inner_PM_eq_primeSide` and
  `GppScattWeil.inner_arch_sub_PM`; `L < log 2` makes it empty for every `M`
  (`inner_PM_eq_primeSide_of_lt_log_two`); `M = 0` has `P_0 = 0`, so `primeSide g` is the whole sum
  (`primeSide_eq_withheld_zero`).

Scope and inputs: identities between finite quadratic forms of a real test function. For
`f ≥ 0` the withheld sum is a sum of nonnegative terms; for general `f` it is a finite signed sum of
values of an autocorrelation. No zero of `ζ`, no sign of the zero sum and no positivity hypothesis
enters.
-/

open scoped ContDiff InnerProductSpace
open MeasureTheory GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppCommStabLag
  GppMeyerSpectralWeil GppWeilArchForm GppArithmeticReflection GppArchScattering GppXiZeroCounting
  GppWeilCriterion GppWeilPrimeForm

noncomputable section

namespace GppWeilPrimeFormWithheld

/-- `L < log (N + 1)` forces `⌊e^L⌋ ≤ N`. -/
theorem floor_le_of_lt_log {L : ℝ} {N : ℕ} (hN : L < Real.log ((N : ℝ) + 1)) :
    ⌊Real.exp L⌋₊ ≤ N := by
  have h1 : Real.exp L < (N : ℝ) + 1 := (Real.lt_log_iff_exp_lt (by positivity)).mp hN
  have h2 : ⌊Real.exp L⌋₊ < N + 1 := by
    rw [Nat.floor_lt (Real.exp_pos L).le]
    exact_mod_cast h1
  omega

/-- **`⟪f, A_M f⟫` for every cutoff `M`**, with the series truncated at any `N`, `L < log (N+1)`. -/
theorem inner_AM_trunc {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M N : ℕ} (hN : L < Real.log ((N : ℝ) + 1)) :
    inner ℂ ((schw hf).toLp 2) (AM M ((schw hf).toLp 2)) =
      ((∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p * ∑ k ∈ Finset.range N,
        (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
          autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  set ft : L2R := (schw hf).toLp 2 with hft
  unfold AM
  rw [sum_apply, inner_sum]
  set F : ℕ → ℝ := fun n => Real.log n * ∑ k ∈ Finset.range N,
    (((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * Real.log n)
    with hF
  have hterm : ∀ p ∈ primesUpTo M, inner ℂ ft (A p ft) = ((F (p : ℕ) : ℝ) : ℂ) := by
    intro p hp
    unfold A
    rw [_root_.smul_apply, inner_smul_right,
      inner_R_sub_one_schw hf hsupp hN (one_lt_of_mem hp)]
    simp only [hF, lg]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, sum_primesUpTo F M]

/-- **`⟪f, P_M^{lag} f⟫` for every cutoff `M`**: twice the finite sum over primes `≤ M` with every
power (truncated at `N`, `L < log (N+1)`). -/
theorem inner_PM_trunc {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M N : ℕ} (hN : L < Real.log ((N : ℝ) + 1)) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((2 * ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p * ∑ k ∈ Finset.range N,
        (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
          autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  set ft : L2R := (schw hf).toLp 2 with hft
  have h1 := inner_AM_trunc (M := M) hf hsupp hN
  rw [← hft] at h1
  set r : ℝ := ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p * ∑ k ∈ Finset.range N,
    (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
      autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) with hr
  have h2 : inner ℂ (AM M ft) ft = ((r : ℝ) : ℂ) := by
    have := inner_conj_symm (𝕜 := ℂ) ft (AM M ft)
    rw [h1] at this
    have h3 := congrArg (starRingEnd ℂ) this
    simpa using h3
  unfold PM
  rw [_root_.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, h1, h2]
  push_cast
  ring

/-- **The prime form with the withheld primes.** `M ≤ N`, `L < log (N+1)`. -/
theorem inner_PM_eq_primeSide_sub_withheld_le {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M N : ℕ} (hMN : M ≤ N)
    (hN : L < Real.log ((N : ℝ) + 1)) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) -
        2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p),
          Real.log p * ∑ k ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
            autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  set F : ℕ → ℝ := fun p => Real.log p * ∑ k ∈ Finset.range N,
    (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) * autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p)
    with hF
  have hfull := inner_PM_trunc (M := N) hf hsupp hN
  have hprime := inner_PM_eq_primeSide_floor hf hsupp (floor_le_of_lt_log hN)
  have hall : 2 * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, F p =
      GppWeilLadder.primeSide (autocorr f) := by
    have := hfull.symm.trans hprime
    exact_mod_cast this
  have hsplit : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, F p =
      ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, F p +
        ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p), F p := by
    have h := Finset.sum_filter_add_sum_filter_not ((Finset.range (N + 1)).filter Nat.Prime)
      (fun p => M < p) F
    have hset : ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => ¬ M < p) =
        (Finset.range (M + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpM⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hp1, hp⟩
        exact ⟨⟨by omega, hp⟩, by omega⟩
    rw [hset] at h
    linarith
  rw [inner_PM_trunc (M := M) hf hsupp hN]
  congr 1
  rw [← hall, hsplit]
  ring

/-- **The prime form with the withheld primes, every `M`.** `L < log (N+1)`; `M` is arbitrary. -/
theorem inner_PM_eq_primeSide_sub_withheld {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (M : ℕ) {N : ℕ}
    (hN : L < Real.log ((N : ℝ) + 1)) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) -
        2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p),
          Real.log p * ∑ k ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
            autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  rcases le_total M N with hMN | hNM
  · exact inner_PM_eq_primeSide_sub_withheld_le hf hsupp hMN hN
  · have hempty : ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp
      have : p < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      omega
    rw [hempty, Finset.sum_empty, mul_zero, sub_zero]
    exact inner_PM_eq_primeSide_floor hf hsupp ((floor_le_of_lt_log hN).trans hNM)

/-- **`HasArch` form.** For `k` with `HasArch f_L2 k` (`k = H_arch f`), every `M`, `L < log (N+1)`:
`⟪f, k⟫ − ⟪f, P_M^{lag} f⟫ = (weilForm g − poleTerm g) + 2 Σ_{p ≤ N, M < p} …`. -/
theorem inner_arch_sub_PM_withheld {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (M : ℕ) {N : ℕ}
    (hN : L < Real.log ((N : ℝ) + 1)) {k : L2R} (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((weilForm (autocorr f) - poleTerm (autocorr f) +
        2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p),
          Real.log p * ∑ j ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j + 1) *
            autocorr f (((j + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  obtain ⟨k0, hk0, hin⟩ := exists_hasArch hf
  rw [GppScattWeil.hasArch_unique hk hk0, hin, inner_PM_eq_primeSide_sub_withheld hf hsupp M hN]
  unfold weilForm
  push_cast
  ring

/-- **With the explicit formula**, the same identity reads `(Σ_ρ m(ρ) ĝ(ρ) − 2 f̂(1) f̂(0)) + R`. -/
theorem inner_arch_sub_PM_withheld_zeroSum {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (M : ℕ) {N : ℕ}
    (hN : L < Real.log ((N : ℝ) + 1)) {k : L2R} (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) *
          spectralTransform (autocorr f) ρ) -
        2 * (spectralTransform f 1 * spectralTransform f 0)) +
      ((2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p),
          Real.log p * ∑ j ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j + 1) *
            autocorr f (((j + 1 : ℕ) : ℝ) * Real.log p) : ℝ) : ℂ) := by
  rw [inner_arch_sub_PM_withheld hf hsupp M hN hk, Complex.ofReal_add, Complex.ofReal_sub,
    (GppExplicitFormulaAssembly.explicit_formula_zeroSum hf).2,
    GppPacketPairing.poleTerm_autocorr hf]

/-! ### Consistency checks -/

/-- `L < log (⌊e^L⌋₊ + 1)`: `N = ⌊e^L⌋₊` is an admissible truncation. -/
theorem lt_log_floor_add_one (L : ℝ) : L < Real.log ((⌊Real.exp L⌋₊ : ℝ) + 1) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr (Nat.lt_floor_add_one (Real.exp L))

/-- Under `NoPrimeGap M L` every withheld term vanishes: a prime `p > M` has `e^L ≤ p`, so all its
lags `k log p ≥ L` are outside the support of `g`. -/
theorem withheld_eq_zero_of_noPrimeGap {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) (N : ℕ) :
    ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => M < p),
        Real.log p * ∑ k ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
          autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp'.1).2
  have hexp : Real.exp L ≤ (p : ℝ) := hM p hprime hp'.2
  have hlog : L ≤ Real.log p := (Real.le_log_iff_exp_le (by exact_mod_cast hprime.pos)).mpr hexp
  have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hz : ∀ k ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
      autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) = 0 := by
    intro k _
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hx : L ≤ |((k + 1 : ℕ) : ℝ) * Real.log p| := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    rw [autocorr_eq_zero_of_le_abs hsupp hx, mul_zero]
  rw [Finset.sum_eq_zero hz, mul_zero]

/-- **Recovery of `inner_PM_eq_primeSide`.** The withheld form with `N = ⌊e^L⌋₊` and
`withheld_eq_zero_of_noPrimeGap` give back the sharp prime form. -/
theorem inner_PM_eq_primeSide_of_noPrimeGap {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) := by
  rw [inner_PM_eq_primeSide_sub_withheld hf hsupp M (lt_log_floor_add_one L),
    withheld_eq_zero_of_noPrimeGap hsupp hM, mul_zero, sub_zero]

/-- **Recovery of `GppScattWeil.inner_arch_sub_PM`.** -/
theorem inner_arch_sub_PM_of_noPrimeGap {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {M : ℕ} (hM : NoPrimeGap M L) {k : L2R}
    (hk : HasArch ((schw hf).toLp 2) k) :
    inner ℂ ((schw hf).toLp 2) k - inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((weilForm (autocorr f) - poleTerm (autocorr f) : ℝ) : ℂ) := by
  rw [inner_arch_sub_PM_withheld hf hsupp M (lt_log_floor_add_one L) hk,
    withheld_eq_zero_of_noPrimeGap hsupp hM, mul_zero, add_zero]

/-- **Edge `L < log 2`.** No prime power lies below `e^L`, so the withheld sum is empty for every
`M` (`N = 1`) and `⟪f, P_M^{lag} f⟫ = primeSide g` for **every** `M`, including `M = 0`. -/
theorem inner_PM_eq_primeSide_of_lt_log_two {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) (M : ℕ) :
    inner ℂ ((schw hf).toLp 2) (PM M ((schw hf).toLp 2)) =
      ((GppWeilLadder.primeSide (autocorr f) : ℝ) : ℂ) := by
  have hN : L < Real.log (((1 : ℕ) : ℝ) + 1) := by norm_num; exact hL
  rw [inner_PM_eq_primeSide_sub_withheld hf hsupp M hN]
  have hempty : ((Finset.range (1 + 1)).filter Nat.Prime).filter (fun p => M < p) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    have h1 : p < 1 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have h2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    omega
  rw [hempty, Finset.sum_empty, mul_zero, sub_zero]

/-- `P_0^{lag} = 0`: no prime is `≤ 0`. -/
theorem PM_zero : PM 0 = 0 := by
  have h : primesUpTo 0 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    have := (mem_primesUpTo.mp hp)
    have h2 := this.1.two_le
    omega
  simp [PM, AM, h]

/-- **Edge `M = 0`.** `P_0 = 0`, so `primeSide g` is the whole withheld sum. -/
theorem primeSide_eq_withheld_zero {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) {N : ℕ} (hN : L < Real.log ((N : ℝ) + 1)) :
    GppWeilLadder.primeSide (autocorr f) =
      2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => 0 < p),
        Real.log p * ∑ k ∈ Finset.range N, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) *
          autocorr f (((k + 1 : ℕ) : ℝ) * Real.log p) := by
  have h := inner_PM_eq_primeSide_sub_withheld hf hsupp 0 hN
  rw [PM_zero] at h
  simp only [_root_.zero_apply, inner_zero_right] at h
  have h' := Complex.ofReal_injective (h.symm.trans (by rfl))
  linarith

end GppWeilPrimeFormWithheld

#print axioms GppWeilPrimeFormWithheld.inner_PM_trunc
#print axioms GppWeilPrimeFormWithheld.inner_PM_eq_primeSide_sub_withheld
#print axioms GppWeilPrimeFormWithheld.inner_arch_sub_PM_withheld
#print axioms GppWeilPrimeFormWithheld.inner_arch_sub_PM_withheld_zeroSum
#print axioms GppWeilPrimeFormWithheld.withheld_eq_zero_of_noPrimeGap
#print axioms GppWeilPrimeFormWithheld.inner_PM_eq_primeSide_of_noPrimeGap
#print axioms GppWeilPrimeFormWithheld.inner_arch_sub_PM_of_noPrimeGap
#print axioms GppWeilPrimeFormWithheld.inner_PM_eq_primeSide_of_lt_log_two
#print axioms GppWeilPrimeFormWithheld.PM_zero
#print axioms GppWeilPrimeFormWithheld.primeSide_eq_withheld_zero
