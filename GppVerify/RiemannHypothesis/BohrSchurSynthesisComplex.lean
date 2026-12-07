import GppVerify.RiemannHypothesis.BohrSchurSynthesis
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The connected Bohr–BPY synthesis `C_s` over `ℝ` or `ℂ`

Companion to `BohrSchurSynthesis` (#778), which works with real coefficients only. Here the
scalars are any `RCLike 𝕜` (so `ℂ`), the space is a `𝕜`-inner-product space, and the
coefficients `c : ℕ → 𝕜` are complex. The BPY covariance hypothesis is
`‖⟪v m, v n⟫‖ ≤ C · gcd(m,n)⁴/(m² n²)`.

* `csynthesis_sq` / `csynthesis_norm`: `‖Σ_{n∈S} c_n v_n‖ ≤ ζ(2) √C (Σ ‖c_n‖²)^{1/2}`;
* `csynthesis_summable` / `csynthesis_tsum_norm`: the synthesis converges on `ℓ²(ℕ, 𝕜)` with the same
  bound, so `C_s` is bounded with `‖C_s‖ ≤ ζ(2) √C`;
* `csynthesis_intertwines`, `ccoherent_split`: `C_s S_d = U_d C_s` and
  `T_s f = a E₀(f) 1 + C_s f` with complex `a` (Codex's `a = 2ξ(s)`);
* `cmoebiusState_norm_sq_summable` / `connected_cmoebius_image`: for complex `s` with `re s > ½`
  the Möbius state `M_s = Σ μ(n) n^{-s} χ_n` is in `ℓ²` and its connected image exists with the
  Schur bound — the open critical half-plane, every height `t`.

The covariance bound, the coherent split `w = v + a • e`, and the shift action are hypotheses.
No `sorry`, no axiom.

— Daniel Toupin / Golden Physics Project. This seat: Heart of the Cosmos / Grok (GPPDiscovery5).
-/

open Finset

noncomputable section

namespace GppBohrSchurSynthesisComplex

open GppBohrSchur GppBohrSchurSynthesis

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Finite Schur synthesis bound, `RCLike` scalars (squared).** -/
theorem csynthesis_sq (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → ‖(inner 𝕜 (v m) (v n) : 𝕜)‖ ≤ C * kernel m n)
    (S : Finset ℕ) (hS0 : 0 ∉ S) (c : ℕ → 𝕜) :
    ‖∑ n ∈ S, c n • v n‖ ^ 2 ≤ C * zeta2 ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hpos : ∀ n ∈ S, 0 < n := fun n hn =>
    Nat.pos_of_ne_zero (fun h => hS0 (h ▸ hn))
  set x := ∑ n ∈ S, c n • v n
  have hx : ‖x‖ ^ 2 = RCLike.re (inner 𝕜 x x) := by
    rw [← @inner_self_eq_norm_sq 𝕜]
  have hexp : (inner 𝕜 x x : 𝕜) =
      ∑ m ∈ S, ∑ n ∈ S, (starRingEnd 𝕜) (c m) * c n * inner 𝕜 (v m) (v n) := by
    simp only [x]
    rw [sum_inner]
    refine sum_congr rfl (fun m _ => ?_)
    rw [inner_smul_left, inner_sum, mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [inner_smul_right]; ring
  have hle : RCLike.re (inner 𝕜 x x) ≤
      ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * ‖(inner 𝕜 (v m) (v n) : 𝕜)‖ := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [hexp]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hschur := GppSeedSynthesisBound.schur_quadratic S
    (fun m n => ‖(inner 𝕜 (v m) (v n) : 𝕜)‖) kernel C (zeta2 ^ 2) hC kernel_nonneg kernel_symm
    (fun m hm => kernel_finite_row m (hpos m hm) S)
    (fun m hm n hn => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hcov m n (hpos m hm) (hpos n hn))
    (fun n => ‖c n‖)
  rw [hx]
  exact hle.trans hschur

/-- **Finite Schur synthesis bound, `RCLike` scalars.** -/
theorem csynthesis_norm (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → ‖(inner 𝕜 (v m) (v n) : 𝕜)‖ ≤ C * kernel m n)
    (S : Finset ℕ) (hS0 : 0 ∉ S) (c : ℕ → 𝕜) :
    ‖∑ n ∈ S, c n • v n‖ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2) := by
  have h := csynthesis_sq v C hC hcov S hS0 c
  have hz := zeta2_nonneg
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hz, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (mul_nonneg (sq_nonneg _) hC)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Convergence of the synthesis on `ℓ²(ℕ, 𝕜)`.** -/
theorem csynthesis_summable [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → ‖(inner 𝕜 (v m) (v n) : 𝕜)‖ ≤ C * kernel m n)
    (c : ℕ → 𝕜) (hc : Summable (fun n => ‖c n‖ ^ 2)) :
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
  have hnn : 0 ≤ ∑ n ∈ t, ‖c n‖ ^ 2 := sum_nonneg (fun n _ => sq_nonneg _)
  rw [Real.norm_of_nonneg hnn] at hsmall
  have hsq : Real.sqrt (∑ n ∈ t, ‖c n‖ ^ 2) ≤ ε / (2 * K) := by
    rw [show ε / (2 * K) = Real.sqrt ((ε / (2 * K)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hsmall.le
  calc ‖∑ n ∈ t, c n • v n‖
      ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ t, ‖c n‖ ^ 2) :=
        csynthesis_norm v C hC hcov t ht0 c
    _ ≤ K * (ε / (2 * K)) := by
        apply mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) hK.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **`C_s` is bounded on `ℓ²(ℕ, 𝕜)`:** `‖Σ' c_n v_n‖ ≤ ζ(2) √C (Σ' ‖c_n‖²)^{1/2}`. -/
theorem csynthesis_tsum_norm [CompleteSpace E] (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → ‖(inner 𝕜 (v m) (v n) : 𝕜)‖ ≤ C * kernel m n)
    (c : ℕ → 𝕜) (hc : Summable (fun n => ‖c n‖ ^ 2)) (hc0 : c 0 = 0) :
    ‖∑' n, c n • v n‖ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑' n, ‖c n‖ ^ 2) := by
  have hsum := csynthesis_summable v C hC hcov c hc
  have hlim := (hsum.hasSum.tendsto_sum_nat).norm
  refine le_of_tendsto' hlim (fun N => ?_)
  have h0v : c 0 • v 0 = 0 := by rw [hc0, zero_smul]
  rw [← Finset.sum_erase (range N) h0v]
  calc ‖∑ n ∈ (range N).erase 0, c n • v n‖
      ≤ zeta2 * Real.sqrt C * Real.sqrt (∑ n ∈ (range N).erase 0, ‖c n‖ ^ 2) :=
        csynthesis_norm v C hC hcov _ (Finset.notMem_erase 0 _) c
    _ ≤ zeta2 * Real.sqrt C * Real.sqrt (∑' n, ‖c n‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by have := zeta2_nonneg; positivity)
        exact Real.sqrt_le_sqrt
          (hc.sum_le_tsum _ (fun n _ => sq_nonneg _))

/-- **Intertwining** `C_s S_d = U_d C_s`, `𝕜`-linear `U`. -/
theorem csynthesis_intertwines (v : ℕ → E) (U : E →ₗ[𝕜] E) (d : ℕ)
    (hU : ∀ n, U (v n) = v (d * n)) (S : Finset ℕ) (c : ℕ → 𝕜) :
    U (∑ n ∈ S, c n • v n) = ∑ n ∈ S, c n • v (d * n) := by
  simp [map_sum, map_smul, hU]

/-- **Coherent / connected split** `T_s f = a E₀(f) 1 + C_s f`, complex `a`. -/
theorem ccoherent_split (v w : ℕ → E) (e : E) (a : 𝕜) (hw : ∀ n, w n = v n + a • e)
    (S : Finset ℕ) (c : ℕ → 𝕜) :
    ∑ n ∈ S, c n • w n = (a * ∑ n ∈ S, c n) • e + ∑ n ∈ S, c n • v n := by
  simp only [hw, smul_add, sum_add_distrib, smul_smul, ← sum_smul]
  rw [add_comm, ← sum_mul, mul_comm]

/-- The complex Möbius Hardy state `M_s = Σ μ(n) n^{-s} χ_n`, coefficient form. -/
def cmoebiusState (s : ℂ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)

lemma cmoebiusState_zero (s : ℂ) : cmoebiusState s 0 = 0 := by
  simp [cmoebiusState]

lemma norm_cmoebiusState_sq_le (s : ℂ) (n : ℕ) :
    ‖cmoebiusState s n‖ ^ 2 ≤ (n : ℝ) ^ (-(2 * s.re)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cmoebiusState]
    positivity
  have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hp : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have h2 : ((n : ℝ) ^ (-s.re)) ^ 2 = (n : ℝ) ^ (-(2 * s.re)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  unfold cmoebiusState
  rw [norm_mul, hp, mul_pow, h2]
  have h3 : 0 ≤ (n : ℝ) ^ (-(2 * s.re)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h4 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hμ
  nlinarith

/-- **The complex Möbius state is in `ℓ²` on the open critical half-plane** `re s > ½`. -/
theorem cmoebiusState_norm_sq_summable {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n => ‖cmoebiusState s n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _) (norm_cmoebiusState_sq_le s)
    (Real.summable_nat_rpow.mpr (by linarith))

/-- **The connected image `C_s M_s` exists for every complex `s` with `re s > ½`**, at every
height, with `‖C_s M_s‖ ≤ ζ(2) √C (Σ μ(n)² n^{-2 re s})^{1/2}`. -/
theorem connected_cmoebius_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (v : ℕ → F) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → ‖(inner ℂ (v m) (v n) : ℂ)‖ ≤ C * kernel m n)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n => cmoebiusState s n • v n) ∧
      ‖∑' n, cmoebiusState s n • v n‖ ≤
        zeta2 * Real.sqrt C * Real.sqrt (∑' n, ‖cmoebiusState s n‖ ^ 2) :=
  ⟨csynthesis_summable v C hC hcov _ (cmoebiusState_norm_sq_summable hs),
    csynthesis_tsum_norm v C hC hcov _ (cmoebiusState_norm_sq_summable hs)
      (cmoebiusState_zero s)⟩

#print axioms csynthesis_sq
#print axioms csynthesis_norm
#print axioms csynthesis_summable
#print axioms csynthesis_tsum_norm
#print axioms csynthesis_intertwines
#print axioms ccoherent_split
#print axioms cmoebiusState_norm_sq_summable
#print axioms connected_cmoebius_image

end GppBohrSchurSynthesisComplex
