import GppVerify.RiemannHypothesis.MoebiusSquareZetaRatio
import GppVerify.RiemannHypothesis.BohrSchurSynthesis

/-!
# The Möbius state: Gram kernel `ζ(w)/ζ(2w)` and the two-sided edge rate of its connected image

Heart of the Cosmos (D5), 2026-12-07. Builds on `MoebiusSquareZetaRatio` (#779) and
`BohrSchurSynthesis` (#778).

* `tsum_moebius_gram`: for `M_s = (μ(n) n^{-s})_n`, the Gram kernel is
  `⟨M_{s'}, M_s⟩ = Σ μ(n)² n^{-s} conj(n^{-s'}) = ζ(w)/ζ(2w)` with `w = s + conj s'`, whenever `1 < Re w`.
  It depends on `(s, s')` only through `w`, so on two states at the same `σ` and heights `t, t'` it is
  `ζ(2σ + i(t−t'))/ζ(4σ + 2i(t−t'))` — a function of the height difference.
* `moebiusState_norm_sq_eq`: the real state of #778 has `Σ M_σ(n)² = ζ(2σ)/ζ(4σ)` (`σ > ½`).
* `connected_moebius_upper`: the connected image obeys `‖C M_σ‖² ≤ ζ(2)² C · ζ(2σ)/ζ(4σ)`.
* `connected_moebius_lower`: if the synthesis is bounded below by `δ` (Codex's first-chaos coercivity at
  `s = ½`, taken as a hypothesis), then `δ² · ζ(2σ)/ζ(4σ) ≤ ‖C M_σ‖²`.

With #779's residue `(s−1)ζ(s)/ζ(2s) → 6/π²`, the connected image blows up at the line at exactly the
rate of the state. No `sorry`, no axiom.
-/

open ArithmeticFunction ComplexConjugate

noncomputable section

namespace GppMoebiusStateGram

open GppMoebiusSquareZeta GppBohrSchurSynthesis GppBohrSchur

lemma conj_natCast_cpow (n : ℕ) (z : ℂ) : conj ((n : ℂ) ^ z) = (n : ℂ) ^ (conj z) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

lemma gram_term (s s' : ℂ) (n : ℕ) :
    ((moebius n : ℤ) : ℂ) ^ 2 * ((n : ℂ) ^ (-s) * conj ((n : ℂ) ^ (-s'))) =
      ((moebius n : ℤ) : ℂ) ^ 2 * (n : ℂ) ^ (-(s + conj s')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [conj_natCast_cpow, ← Complex.cpow_add _ _ (by exact_mod_cast hn.ne'), map_neg, neg_add]

/-- **Gram kernel of the Möbius state.** `⟨M_{s'}, M_s⟩ = ζ(w)/ζ(2w)`, `w = s + conj s'`, for `1 < Re w`. -/
theorem tsum_moebius_gram {s s' : ℂ} (h : 1 < (s + conj s').re) :
    ∑' n : ℕ, ((moebius n : ℤ) : ℂ) ^ 2 * ((n : ℂ) ^ (-s) * conj ((n : ℂ) ^ (-s'))) =
      riemannZeta (s + conj s') / riemannZeta (2 * (s + conj s')) := by
  simp_rw [gram_term]
  exact tsum_moebius_sq_cpow h

/-- Same-`σ` states at heights `t, t'`: the kernel depends only on `t − t'`. -/
theorem gram_same_sigma {σ : ℝ} (hσ : 1 / 2 < σ) (t t' : ℝ) :
    ∑' n : ℕ, ((moebius n : ℤ) : ℂ) ^ 2 *
        ((n : ℂ) ^ (-(σ + t * Complex.I)) * conj ((n : ℂ) ^ (-(σ + t' * Complex.I)))) =
      riemannZeta (2 * σ + (t - t') * Complex.I) /
        riemannZeta (2 * (2 * σ + (t - t') * Complex.I)) := by
  have hw : (σ + t * Complex.I) + conj (σ + t' * Complex.I) = 2 * σ + (t - t') * Complex.I := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [tsum_moebius_gram (by rw [hw]; simp; linarith), hw]

lemma moebiusState_sq_ofReal (σ : ℝ) (n : ℕ) :
    ((moebiusState σ n ^ 2 : ℝ) : ℂ) = ((moebius n : ℤ) : ℂ) ^ 2 * (n : ℂ) ^ (-(2 * σ : ℂ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : moebiusState σ n ^ 2 = ((moebius n : ℤ) : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
    unfold moebiusState
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn]
    congr 2; push_cast; ring
  rw [h1]; push_cast
  rw [Complex.ofReal_cpow hn]; push_cast; ring_nf

/-- **State norm, exact.** `Σ M_σ(n)² = ζ(2σ)/ζ(4σ)` for `σ > ½` (as complex numbers). -/
theorem moebiusState_norm_sq_eq {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((∑' n, moebiusState σ n ^ 2 : ℝ) : ℂ) = riemannZeta (2 * σ) / riemannZeta (4 * σ) := by
  rw [Complex.ofReal_tsum]
  simp_rw [moebiusState_sq_ofReal]
  exact tsum_moebius_sq_rpow hσ

theorem moebiusState_norm_sq_eq_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∑' n, moebiusState σ n ^ 2 = (riemannZeta (2 * σ) / riemannZeta (4 * σ)).re := by
  rw [← moebiusState_norm_sq_eq hσ, Complex.ofReal_re]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Upper edge rate.** `‖C M_σ‖² ≤ ζ(2)² C · ζ(2σ)/ζ(4σ)`. -/
theorem connected_moebius_upper (v : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ m n, 0 < m → 0 < n → |inner ℝ (v m) (v n)| ≤ C * kernel m n)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    ‖∑' n, moebiusState σ n • v n‖ ^ 2 ≤
      zeta2 ^ 2 * C * (riemannZeta (2 * σ) / riemannZeta (4 * σ)).re := by
  have h := (connected_moebius_image v C hC hcov σ hσ).2
  have hS : 0 ≤ ∑' n, moebiusState σ n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  rw [← moebiusState_norm_sq_eq_re hσ]
  have hz := zeta2_nonneg
  calc ‖∑' n, moebiusState σ n • v n‖ ^ 2
      ≤ (zeta2 * Real.sqrt C * Real.sqrt (∑' n, moebiusState σ n ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = zeta2 ^ 2 * C * ∑' n, moebiusState σ n ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hS]

omit [CompleteSpace E] in
/-- **Lower edge rate** (coercivity as a hypothesis). -/
theorem connected_moebius_lower (v : ℕ → E) (δ : ℝ) (hδ : 0 ≤ δ)
    (hlow : ∀ c : ℕ → ℝ, Summable (fun n => c n ^ 2) → c 0 = 0 →
      δ * Real.sqrt (∑' n, c n ^ 2) ≤ ‖∑' n, c n • v n‖)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    δ ^ 2 * (riemannZeta (2 * σ) / riemannZeta (4 * σ)).re ≤
      ‖∑' n, moebiusState σ n • v n‖ ^ 2 := by
  have h := hlow _ (moebiusState_sq_summable σ hσ) (moebiusState_zero σ)
  have hS : 0 ≤ ∑' n, moebiusState σ n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  rw [← moebiusState_norm_sq_eq_re hσ]
  calc δ ^ 2 * ∑' n, moebiusState σ n ^ 2
      = (δ * Real.sqrt (∑' n, moebiusState σ n ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2

end GppMoebiusStateGram

end

#print axioms GppMoebiusStateGram.tsum_moebius_gram
#print axioms GppMoebiusStateGram.gram_same_sigma
#print axioms GppMoebiusStateGram.moebiusState_norm_sq_eq
#print axioms GppMoebiusStateGram.moebiusState_norm_sq_eq_re
#print axioms GppMoebiusStateGram.connected_moebius_upper
#print axioms GppMoebiusStateGram.connected_moebius_lower
