import GppVerify.RiemannHypothesis.BohrSchurGcdBound
import GppVerify.RiemannHypothesis.SeedSynthesisBound
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The connected Bohr–BPY synthesis `C_s` is bounded on `ℓ²`

Source: Codex, CODEX_RESEARCH_NOTES.md §B (2026-09-27, "Exact bounded intertwiner from prime-torus Hardy
space to the connected BPY field", Theorem 8), building on `BohrSchurGcdBound` (#777).

Let `v n` (`n ≥ 1`) be vectors in a real inner-product space with the BPY covariance bound
`|⟪v m, v n⟫| ≤ C · gcd(m,n)⁴ / (m² n²)` (the centered vectors `Ω̃_{n,s}`). Then:

* `gcd_synthesis_sq` / `gcd_synthesis_norm`: for every finite `S ⊆ ℕ_{≥1}`,
  `‖Σ_{n∈S} c_n v_n‖ ≤ ζ(2) √C (Σ c_n²)^{1/2}` — the cutoff-independent Schur bound;
* `gcd_synthesis_summable` / `gcd_synthesis_tsum_norm`: in a complete space, for every square-summable
  `c` with `c 0 = 0`, the synthesis `Σ c_n v_n` converges and obeys the same bound — so
  `C_s (Σ c_n χ_n) = Σ c_n Ω̃_n` is a bounded map `ℓ² → E` with `‖C_s‖ ≤ ζ(2) √C`;
* `synthesis_intertwines`: if `U` sends `v n` to `v (d n)`, then `U ∘ C = C ∘ S_d` on finite sums
  (Codex's `C_s S_d = U_d C_s`);
* `coherent_split`: if the uncentered vectors are `w n = v n + a • e`, then
  `Σ c_n w_n = (a · Σ c_n) • e + Σ c_n v_n` (Codex's `T_s f = a E₀(f) 1 + C_s f`);
* `euler_eval_unbounded`: the Euler evaluation `E₀(c) = Σ c_n` admits no bound
  `|E₀ c|² ≤ B Σ c_n²` — the whole obstruction is this one rank-one channel;
* `sqrt_multiplier_unbounded`: the diagonal `√n` multiplier admits no `ℓ²` bound (Flint's √n gap: the
  `√n` cannot be put on the operator side, it belongs to the state);
* `moebiusState_sq_summable` / `connected_moebius_image`: for real `σ > ½` the Möbius state
  `M_σ = Σ μ(n) n^{-σ} χ_n` is in `ℓ²`, so the connected image `C_σ M_σ` exists with the Schur bound;
* `moebiusState_half_not_sq_summable`: at `σ = ½` it is not (`Σ μ(n)²/n ≥ Σ_p 1/p = ∞`) — the edge
  of the state is exactly the critical line.

## Taken as hypotheses

The BPY covariance bound itself (`hcov`), the identification `w n = v n + a • e` with `a = 2ξ(s)`, and the
multiplicative-shift action `U v n = v (d n)` are hypotheses: no Gaussian field model is built here.
Real coefficients and a real inner-product space only.

No `sorry`, no axiom.
-/

open Finset

noncomputable section

namespace GppBohrSchurSynthesis

open GppBohrSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma zeta2_nonneg : 0 ≤ zeta2 :=
  tsum_nonneg (fun k => by positivity)

lemma kernel_symm (m n : ℕ) : kernel m n = kernel n m := by
  unfold kernel; rw [Nat.gcd_comm]; ring

/-- Finite row sums of the gcd kernel are at most `ζ(2)²`. -/
lemma kernel_finite_row (m : ℕ) (hm : 0 < m) (S : Finset ℕ) :
    ∑ n ∈ S, kernel m n ≤ zeta2 ^ 2 := by
  obtain ⟨hs, hb⟩ := schur_row_bound m hm
  exact (hs.sum_le_tsum S (fun n _ => kernel_nonneg m n)).trans hb

/-- **Finite Schur synthesis bound (squared).** -/
theorem gcd_synthesis_sq (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    (S : Finset ℕ) (hS0 : 0 ∉ S) (c : ℕ → ℝ) :
    ‖∑ n ∈ S, c n • v n‖ ^ 2 ≤ C * zeta2 ^ 2 * ∑ n ∈ S, c n ^ 2 := by
  have hpos : ∀ n ∈ S, 0 < n := fun n hn =>
    Nat.pos_of_ne_zero (fun h => hS0 (h ▸ hn))
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  calc _ = ∑ m ∈ S, ∑ n ∈ S, c m * c n * inner ℝ (v m) (v n) :=
        sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => by ring))
    _ ≤ C * zeta2 ^ 2 * ∑ m ∈ S, c m ^ 2 :=
        GppSeedSynthesisBound.schur_quadratic S (fun m n => inner ℝ (v m) (v n)) kernel C
          (zeta2 ^ 2) hC kernel_nonneg kernel_symm
          (fun m hm => kernel_finite_row m (hpos m hm) S)
          (fun m hm n hn => hcov m n (hpos m hm) (hpos n hn)) c

/-- **Finite Schur synthesis bound:** `‖Σ c_n v_n‖ ≤ ζ(2) √C (Σ c_n²)^{1/2}`. -/
theorem gcd_synthesis_norm (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    (S : Finset ℕ) (hS0 : 0 ∉ S) (c : ℕ → ℝ) :
    ‖∑ n ∈ S, c n • v n‖ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ S, c n ^ 2) := by
  have h := gcd_synthesis_sq v C hC hcov S hS0 c
  have hz := zeta2_nonneg
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hz, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (mul_nonneg (sq_nonneg _) hC)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Convergence of the synthesis on `ℓ²`.** In a complete space, for square-summable `c` with `c 0 = 0`,
`Σ c_n v_n` converges. -/
theorem gcd_synthesis_summable [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    (c : ℕ → ℝ) (hc : Summable (fun n => c n ^ 2)) :
    Summable (fun n => c n • v n) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  set K := zeta2 * Real.sqrt C + 1
  have hK : 0 < K := by have := zeta2_nonneg; positivity
  have hε' : 0 < (ε / (2 * K)) ^ 2 := by positivity
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hc) _ hε'
  refine ⟨insert 0 s, fun t ht => ?_⟩
  have ht0 : 0 ∉ t := fun h => Finset.disjoint_left.mp ht h (mem_insert_self 0 s)
  have hts : Disjoint t s := Finset.disjoint_of_subset_right (subset_insert 0 s) ht
  have hsmall := hs t hts
  have hnn : 0 ≤ ∑ n ∈ t, c n ^ 2 := sum_nonneg (fun n _ => sq_nonneg _)
  rw [Real.norm_of_nonneg hnn] at hsmall
  have hsq : Real.sqrt (∑ n ∈ t, c n ^ 2) ≤ ε / (2 * K) := by
    rw [show ε / (2 * K) = Real.sqrt ((ε / (2 * K)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hsmall.le
  calc ‖∑ n ∈ t, c n • v n‖
      ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ t, c n ^ 2) :=
        gcd_synthesis_norm v C hC hcov t ht0 c
    _ ≤ K * (ε / (2 * K)) := by
        apply mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) hK.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **`C_s` is bounded on `ℓ²`:** `‖Σ' c_n v_n‖ ≤ ζ(2) √C (Σ' c_n²)^{1/2}` for square-summable `c`
with `c 0 = 0`. -/
theorem gcd_synthesis_tsum_norm [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    (c : ℕ → ℝ) (hc : Summable (fun n => c n ^ 2)) (hc0 : c 0 = 0) :
    ‖∑' n, c n • v n‖ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑' n, c n ^ 2) := by
  have hsum := gcd_synthesis_summable v C hC hcov c hc
  have hlim := (hsum.hasSum.tendsto_sum_nat).norm
  refine le_of_tendsto' hlim (fun N => ?_)
  have h0v : c 0 • v 0 = 0 := by rw [hc0, zero_smul]
  have h0c : c 0 ^ 2 = 0 := by rw [hc0]; ring
  rw [← Finset.sum_erase (range N) h0v]
  calc ‖∑ n ∈ (range N).erase 0, c n • v n‖
      ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ (range N).erase 0, c n ^ 2) :=
        gcd_synthesis_norm v C hC hcov _ (Finset.notMem_erase 0 _) c
    _ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑' n, c n ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by have := zeta2_nonneg; positivity)
        exact Real.sqrt_le_sqrt
          (hc.sum_le_tsum _ (fun n _ => sq_nonneg _))

/-- **Intertwining** `C_s S_d = U_d C_s` on finite sums. -/
theorem synthesis_intertwines (v : ℕ → E) (U : E →ₗ[ℝ] E) (d : ℕ)
    (hU : ∀ n, U (v n) = v (d * n)) (S : Finset ℕ) (c : ℕ → ℝ) :
    U (∑ n ∈ S, c n • v n) = ∑ n ∈ S, c n • v (d * n) := by
  simp [map_sum, map_smul, hU]

/-- **Coherent / connected split** `T_s f = a E₀(f) 1 + C_s f`. -/
theorem coherent_split (v w : ℕ → E) (e : E) (a : ℝ) (hw : ∀ n, w n = v n + a • e)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ S, c n • w n = (a * ∑ n ∈ S, c n) • e + ∑ n ∈ S, c n • v n := by
  simp only [hw, smul_add, sum_add_distrib, smul_smul, ← sum_smul]
  rw [add_comm, ← sum_mul, mul_comm]

/-- **The Euler evaluation `E₀(c) = Σ c_n` is unbounded on `ℓ²`.** -/
theorem euler_eval_unbounded :
    ¬ ∃ B : ℝ, ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∑ n ∈ S, c n) ^ 2 ≤ B * ∑ n ∈ S, c n ^ 2 := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 0)
  have h := hB (range N) (fun _ => 1)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_pow] at h
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hBN : B < N := lt_of_le_of_lt (le_max_left _ _) hN
  nlinarith

/-- **The `√n` multiplier is unbounded on `ℓ²`.** -/
theorem sqrt_multiplier_unbounded :
    ¬ ∃ B : ℝ, ∀ (S : Finset ℕ) (c : ℕ → ℝ),
      ∑ n ∈ S, (Real.sqrt n * c n) ^ 2 ≤ B * ∑ n ∈ S, c n ^ 2 := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have h := hB {N} (fun _ => 1)
  simp only [sum_singleton, mul_one, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at h
  linarith


open ArithmeticFunction in
/-- The real Möbius Hardy state `M_σ = Σ μ(n) n^{-σ} χ_n`, coefficient form (`M_σ 0 = 0`). -/
def moebiusState (σ : ℝ) (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (n : ℝ) ^ (-σ)

open ArithmeticFunction in
lemma moebiusState_sq_le (σ : ℝ) (n : ℕ) : moebiusState σ n ^ 2 ≤ (n : ℝ) ^ (-(2 * σ)) := by
  unfold moebiusState
  have h1 : ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius n : ℤ) : ℝ), sq_abs ((ArithmeticFunction.moebius n : ℤ) : ℝ)]
  have h2 : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [mul_pow, h2]
  have h3 : 0 ≤ (n : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  nlinarith

/-- **The Möbius state is in `ℓ²` on the open critical half-plane** (real `σ > ½`). -/
theorem moebiusState_sq_summable (σ : ℝ) (hσ : 1 / 2 < σ) :
    Summable (fun n => moebiusState σ n ^ 2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _) (moebiusState_sq_le σ)
    (Real.summable_nat_rpow.mpr (by linarith))

lemma moebiusState_zero (σ : ℝ) : moebiusState σ 0 = 0 := by
  simp [moebiusState]

/-- **The connected image `C_σ M_σ` exists for every real `σ > ½`**, with
`‖C_σ M_σ‖ ≤ ζ(2) √C (Σ μ(n)² n^{-2σ})^{1/2}`: the connected channel continues past `Re s = 1`
down to the critical line, while the coherent channel `E₀(M_σ) = Σ μ(n) n^{-σ}` is the unbounded
rank-one evaluation (`euler_eval_unbounded`). -/
theorem connected_moebius_image [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    (σ : ℝ) (hσ : 1 / 2 < σ) :
    Summable (fun n => moebiusState σ n • v n) ∧
      ‖∑' n, moebiusState σ n • v n‖ ≤
        zeta2 * Real.sqrt C * Real.sqrt (∑' n, moebiusState σ n ^ 2) :=
  ⟨gcd_synthesis_summable v C hC hcov _ (moebiusState_sq_summable σ hσ),
    gcd_synthesis_tsum_norm v C hC hcov _ (moebiusState_sq_summable σ hσ)
      (moebiusState_zero σ)⟩

#print axioms connected_moebius_image

/-- **The edge is sharp: `M_{1/2} ∉ ℓ²`.** At `σ = ½`, `Σ μ(n)² / n` diverges (it dominates
`Σ_p 1/p`). The connected state is square-summable on the open half-plane `σ > ½` and leaves `ℓ²`
exactly on the critical line: the line is the log-critical edge of the state, not of the operator. -/
theorem moebiusState_half_not_sq_summable :
    ¬ Summable (fun n => moebiusState (1 / 2) n ^ 2) := by
  intro h
  apply not_summable_one_div_on_primes
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · by_cases hp : n ∈ {p : ℕ | p.Prime}
    · rw [Set.indicator_of_mem hp]; positivity
    · rw [Set.indicator_of_notMem hp]
  · by_cases hp : n ∈ {p : ℕ | p.Prime}
    · rw [Set.indicator_of_mem hp]
      have hp' : n.Prime := hp
      unfold moebiusState
      rw [ArithmeticFunction.moebius_apply_prime hp', mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num [Real.rpow_neg_one]
    · rw [Set.indicator_of_notMem hp]; exact sq_nonneg _

#print axioms moebiusState_half_not_sq_summable


#print axioms gcd_synthesis_tsum_norm
#print axioms coherent_split
#print axioms euler_eval_unbounded
#print axioms sqrt_multiplier_unbounded
#print axioms synthesis_intertwines

end GppBohrSchurSynthesis
