import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Additive-coupling rigidity for multiplicative unimodular sequences

A sequence `α : ℕ → ℂ` is the diagonal of a multiplicative gauge `U_α e_n = α n e_n` on
`ℓ²(ℕ_{>0})`; the additive shift `S e_n = e_{n+1}` has commutator
`[U_α, S] e_n = (α (n+1) - α n) e_{n+1}`, a weighted shift whose singular values are
`‖α (n+1) - α n‖`. The commutator is trace class exactly when `∑ ‖α (n+1) - α n‖` converges.
This module records the elementary arithmetic of that coupling.

* `CompMult α`: complete multiplicativity on `ℕ_{>0}` (Euler locality).
* `Unimodular α`: `‖α n‖ = 1` for `n ≥ 1` (local unitarity).
* `TraceClassShiftComm α`: `∑ ‖α (n+1) - α n‖ < ∞`, the hypothesis `(A1)`. It is a hypothesis
  of the rigidity theorem; the statement below does not derive it from the sewing data.

## Results

* `eq_one_of_compMult_unimodular_traceClass` (Theorem 1): `CompMult α`, `Unimodular α` and
  `TraceClassShiftComm α` together give `α m = 1` for every `m ≥ 1`. In particular the
  dilation line `n ↦ n^{iτ}`, `τ ≠ 0`, lies outside the class cut out by these three
  hypotheses.
* `conj_phase_blind`: conjugating an operator by `c • U` returns the conjugation by `U`, for
  every nonzero scalar `c`. Couplings built from inner conjugation alone therefore cannot
  detect a scalar phase.
* `exists_unimodular_traceClass_not_one`, `exists_compMult_traceClass_not_unimodular`,
  `mTau_compMult_unimodular_not_one` (Theorem 3): each of the three hypotheses of
  Theorem 1 is needed, with an explicit sequence that satisfies the other two.
* `eq_one_of_periodic_compMult` (Theorem 4): a completely multiplicative sequence with
  `α q ≠ 0` and `α (n + q) = λ α n`, `λ ≠ 0`, has `λ = 1` and is identically `1`.
-/

namespace GppAdditiveCoupling

open Filter Topology

/-- Complete multiplicativity on `ℕ_{>0}`. -/
def CompMult (α : ℕ → ℂ) : Prop :=
  α 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → α (m * n) = α m * α n

/-- Local unitarity on `ℕ_{>0}`. -/
def Unimodular (α : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖α n‖ = 1

/-- The shift commutator `[U_α, S]` on `ℓ²(ℕ_{>0})` is trace class: the weighted-shift weights
`‖α (n+1) - α n‖` are summable. -/
def TraceClassShiftComm (α : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => ‖α (n + 2) - α (n + 1)‖)

/-! ### Theorem 1 -/

/-- **Rigidity.** A completely multiplicative unimodular sequence whose shift commutator is
trace class is identically `1` on `ℕ_{>0}`. -/
theorem eq_one_of_compMult_unimodular_traceClass {α : ℕ → ℂ}
    (hM : CompMult α) (hU : Unimodular α) (hA : TraceClassShiftComm α) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  have hcs : CauchySeq (fun n : ℕ => α (n + 1)) := by
    apply cauchySeq_of_summable_dist
    refine hA.congr (fun n => ?_)
    rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hLα : Tendsto α atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).1 hL
  have hLn : ‖L‖ = 1 := by
    have h1 : Tendsto (fun n => ‖α n‖) atTop (𝓝 ‖L‖) := hLα.norm
    have h2 : Tendsto (fun n => ‖α n‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (hU n hn).symm⟩)
    exact tendsto_nhds_unique h1 h2
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at hLn
    simp at hLn
  intro m hm
  have h3 : Tendsto (fun n => α (m * n)) atTop (𝓝 L) :=
    hLα.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id)
  have h4 : Tendsto (fun n => α (m * n)) atTop (𝓝 (α m * L)) :=
    (hLα.const_mul (α m)).congr'
      (eventually_atTop.2 ⟨1, fun n hn => (hM.2 m n hm hn).symm⟩)
  have h5 : α m * L = L := tendsto_nhds_unique h4 h3
  exact mul_right_cancel₀ hL0 (by rw [h5, one_mul])

/-! ### Conjugation phase-blindness -/

/-- Conjugation by a scalar multiple `c • U` of an invertible operator equals conjugation by
`U`: the scalar `c` cancels against `c⁻¹`. -/
theorem conj_phase_blind {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : V ≃ₗ[ℂ] V) (T : V →ₗ[ℂ] V) {c : ℂ} (hc : c ≠ 0) :
    ((c • (U : V →ₗ[ℂ] V)) ∘ₗ T ∘ₗ (c⁻¹ • (U.symm : V →ₗ[ℂ] V))) =
      (U : V →ₗ[ℂ] V) ∘ₗ T ∘ₗ (U.symm : V →ₗ[ℂ] V) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul,
    smul_smul]
  rw [inv_mul_cancel₀ hc, one_smul]

/-! ### Theorem 3: the three hypotheses are independent -/

/-- `‖exp (i a) - exp (i b)‖ ≤ |a - b|` for real `a b`. -/
theorem norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- `exp (i x) ≠ 1` for real `x` with `0 < x < π`. -/
theorem exp_I_ne_one {x : ℝ} (h0 : 0 < x) (hπ : x < Real.pi) :
    Complex.exp (Complex.I * x) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [mul_comm, Complex.exp_ofReal_mul_I_im] at him
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  simp at him
  linarith

/-- The summable bound `1 / (n+1)^2` used for the three trace-class comparisons. -/
theorem summable_inv_sq_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using h

/-- Consecutive differences of `1 / n` are bounded by `1 / (n+1)^2`. -/
theorem abs_inv_diff_le (n : ℕ) :
    |(1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)| ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  push_cast
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [abs_sub_comm, abs_of_nonneg]
  · rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith)

/-- Dropping complete multiplicativity: `n ↦ exp (i / n)` is unimodular with trace-class shift
commutator, is not completely multiplicative, and is not identically `1`. -/
theorem exists_unimodular_traceClass_not_one :
    ∃ α : ℕ → ℂ, Unimodular α ∧ TraceClassShiftComm α ∧ ¬ CompMult α ∧
      ∃ m : ℕ, 1 ≤ m ∧ α m ≠ 1 := by
  refine ⟨fun n => Complex.exp (Complex.I * ((1 / (n : ℝ) : ℝ) : ℂ)), ?_, ?_, ?_, 2, by norm_num, ?_⟩
  · intro n _
    exact Complex.norm_exp_I_mul_ofReal _
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) summable_inv_sq_succ
    refine (norm_exp_I_sub_le _ _).trans ?_
    simpa using abs_inv_diff_le n
  · rintro ⟨h1, -⟩
    have h : Complex.exp (Complex.I * ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 1 :=
      exp_I_ne_one (by norm_num) (by linarith [Real.pi_gt_three])
    exact h h1
  · exact exp_I_ne_one (by norm_num) (by linarith [Real.pi_gt_three])

/-- Dropping unimodularity: `n ↦ 1 / n` is completely multiplicative with trace-class shift
commutator, is not unimodular, and is not identically `1`. -/
theorem exists_compMult_traceClass_not_unimodular :
    ∃ α : ℕ → ℂ, CompMult α ∧ TraceClassShiftComm α ∧ ¬ Unimodular α ∧
      ∃ m : ℕ, 1 ≤ m ∧ α m ≠ 1 := by
  refine ⟨fun n => ((1 / (n : ℝ) : ℝ) : ℂ), ⟨by simp, ?_⟩, ?_, ?_, 2, by norm_num, ?_⟩
  · intro m n _ _
    push_cast
    simp [mul_comm]
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) summable_inv_sq_succ
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_inv_diff_le n
  · intro h
    have := h 2 (by norm_num)
    simp at this
  · intro h
    have := congrArg Complex.re h
    simp at this

/-- The dilation line `m_τ n = exp (i τ log n)`. -/
noncomputable def mTau (τ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((τ * Real.log n : ℝ) : ℂ))

/-- Dropping the trace-class hypothesis: for `τ ≠ 0` the dilation line `m_τ` is completely
multiplicative and unimodular, and is not identically `1`. -/
theorem mTau_compMult_unimodular_not_one {τ : ℝ} (hτ : τ ≠ 0) :
    CompMult (mTau τ) ∧ Unimodular (mTau τ) ∧ ∃ m : ℕ, 1 ≤ m ∧ mTau τ m ≠ 1 := by
  refine ⟨⟨by simp [mTau], ?_⟩, fun n _ => Complex.norm_exp_I_mul_ofReal _, ?_⟩
  · intro m n hm hn
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [mTau]
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm' hn']
    congr 1
    push_cast
    ring
  · by_contra hall
    push Not at hall
    -- two consecutive terms both equal to 1 force a nonzero small phase to equal 1
    obtain ⟨N, hN⟩ := exists_nat_gt (|τ| / Real.pi)
    set n := N + 1 with hn
    have hn1 : (1 : ℝ) ≤ n := by simp [hn]
    have hnpos : (0 : ℝ) < n := by linarith
    have ha := hall n (by omega)
    have hb := hall (n + 1) (by omega)
    set x : ℝ := τ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) with hx
    have hexp : Complex.exp (Complex.I * (x : ℂ)) = 1 := by
      have : Complex.exp (Complex.I * (x : ℂ)) =
          mTau τ (n + 1) / mTau τ n := by
        simp only [mTau, hx]
        rw [← Complex.exp_sub]
        congr 1
        push_cast
        ring
      rw [this, ha, hb, div_one]
    have hlogpos : 0 < Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      rw [sub_pos]
      exact Real.log_lt_log hnpos (by push_cast; linarith)
    have hlogle : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by push_cast; linarith) hnpos.ne']
      calc Real.log (((n + 1 : ℕ) : ℝ) / n) ≤ ((n + 1 : ℕ) : ℝ) / n - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / n := by push_cast; field_simp; ring
    have hxne : x ≠ 0 := mul_ne_zero hτ hlogpos.ne'
    have hxlt : |x| < Real.pi := by
      rw [hx, abs_mul, abs_of_pos hlogpos]
      have hNn : (N : ℝ) + 1 = n := by simp [hn]
      have h1 : |τ| < Real.pi * n := by
        have := (div_lt_iff₀ Real.pi_pos).1 hN
        rw [← hNn]
        nlinarith [Real.pi_pos]
      calc |τ| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) ≤ |τ| * (1 / n) :=
            mul_le_mul_of_nonneg_left hlogle (abs_nonneg _)
        _ < Real.pi := by
          rw [mul_one_div, div_lt_iff₀ hnpos]
          linarith
    rcases lt_or_gt_of_ne hxne with hneg | hpos
    · have h' : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) = 1 := by
        have : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) = (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1
          push_cast
          ring
        rw [this, hexp, inv_one]
      exact exp_I_ne_one (by linarith) (by rw [abs_of_neg hneg] at hxlt; linarith) h'
    · exact exp_I_ne_one hpos (by rw [abs_of_pos hpos] at hxlt; linarith) hexp

/-! ### Theorem 4: period-`q` rigidity -/

/-- **Period-`q` rigidity.** A completely multiplicative sequence with `α q ≠ 0` and
`α (n + q) = λ α n` for a nonzero `λ` has `λ = 1` and is identically `1`. -/
theorem eq_one_of_periodic_compMult {α : ℕ → ℂ} (hM : CompMult α) {q : ℕ} (hq : 1 ≤ q)
    (hαq : α q ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (hper : ∀ n : ℕ, 1 ≤ n → α (n + q) = lam * α n) :
    lam = 1 ∧ ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  have hmul : ∀ m : ℕ, 1 ≤ m → α (m * q) = lam ^ (m - 1) * α q := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hmq : 1 ≤ m * q := Nat.one_le_iff_ne_zero.2 (by positivity)
      have : (m + 1) * q = m * q + q := by ring
      have hp : lam ^ (m + 1 - 1) = lam * lam ^ (m - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this, hper _ hmq, ih, hp]
      ring
  have hpow : ∀ m : ℕ, 1 ≤ m → α m = lam ^ (m - 1) := by
    intro m hm
    have h := hM.2 m q hm hq
    rw [hmul m hm] at h
    exact (mul_right_cancel₀ hαq h).symm
  have h2 : α 2 = lam := by simpa using hpow 2 (by norm_num)
  have h4 : α 4 = lam ^ 3 := by simpa using hpow 4 (by norm_num)
  have h22 : α 4 = α 2 * α 2 := by simpa using hM.2 2 2 (by norm_num) (by norm_num)
  have hl : lam = 1 := by
    have h : lam ^ 3 = lam ^ 2 := by rw [← h4, h22, h2]; ring
    have h' : lam ^ 2 * lam = lam ^ 2 * 1 := by rw [mul_one, ← pow_succ]; exact h
    exact mul_left_cancel₀ (pow_ne_zero 2 hlam) h'
  refine ⟨hl, fun m hm => ?_⟩
  rw [hpow m hm, hl, one_pow]

end GppAdditiveCoupling

#print axioms GppAdditiveCoupling.eq_one_of_compMult_unimodular_traceClass
#print axioms GppAdditiveCoupling.conj_phase_blind
#print axioms GppAdditiveCoupling.exists_unimodular_traceClass_not_one
#print axioms GppAdditiveCoupling.exists_compMult_traceClass_not_unimodular
#print axioms GppAdditiveCoupling.mTau_compMult_unimodular_not_one
#print axioms GppAdditiveCoupling.eq_one_of_periodic_compMult
