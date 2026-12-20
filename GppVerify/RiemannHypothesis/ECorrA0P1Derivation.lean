import GppVerify.RiemannHypothesis.ECorrArpPositivity
import GppVerify.RiemannHypothesis.AdditiveCouplingRigidity

/-!
# Deriving `(A0)` and `(P1)` from four-face sewing: the split and its price

Lane 19 of the `e_corr` continuation. Heart's counsel (Week 29,
2026-12-19) replaced the trace-class hypothesis `(A1)` of
`AdditiveCouplingRigidity` by two weaker hypotheses:

* `(A0)` Cesàro-compactness: the average variation
  `(1/N) ∑_{n<N} ‖α (n+2) - α (n+1)‖` tends to `0`;
* `(P1)` the `s = 1` pole face: the Cesàro mean
  `(1/N) ∑_{n<N} α (n+1)` tends to a nonzero limit `L`.

Together with complete multiplicativity `(M)` they force `α ≡ 1` on
positives, with no unimodularity and no trace class
(`eq_one_of_compMult_a0_p1`, via the finite-window bound
`norm_cesaroMean_sub_le`). This module prices the derivation of the
two hypotheses from the four-face sewing data, and the two prices are
different in kind.

* **`(A0)` is sewing-side, given Item 2.** Hilbert–Schmidt shift
  commutator implies `(A0)` (`a0_of_hilbertSchmidt`), with the squared
  rate `avgVar α N ^ 2 ≤ (∑' n, ‖α (n+2) - α (n+1)‖ ^ 2) / N`
  (`avgVar_sq_le_of_hilbertSchmidt`). Sewing plus Item 2 lands exactly
  on the Hilbert–Schmidt rung (lane 2), and the dilation line
  `mTau τ` satisfies `(A0)` for every `τ` (`mTau_a0`). Even the compact
  rung `‖α (n+2) - α (n+1)‖ → 0` implies `(A0)`
  (`a0_of_tendsto_zero_diff`), and trace class implies `(A0)`
  (`a0_of_traceClass`). Quantitatively `(A0)` allows cumulative
  variation `o(N)`; in lane 17's reading the dilation line has
  cumulative variation `|τ| log N + C(τ)` and Dixmier trace `|τ|`
  (asymptotics of the lane note, not part of this module), so `(A0)`
  sits a factor `N / log N` below the weak-`𝔖₁` borderline. The four faces alone, without Item 2, do not give
  `(A0)`: the prime-2 flip `flipSeq n = (-1) ^ (n.factorization 2)` is
  completely multiplicative and unimodular, hence a model of the
  sewing algebra with coefficients `Re α = ±1`, and its average
  variation is at least `1/2` along `N = 4K` (`flipSeq_not_a0`; the
  exact limit is `4/3`, proved in the lane note by `v₂` density).
  The derivation cost of `(A0)` is exactly Item 2 continuity, not the
  faces.

* **`(P1)` is the anchor.** The dilation line satisfies `(M)`,
  unimodularity, Hilbert–Schmidt and `(A0)`, and fails `(P1)` for
  every `τ ≠ 0` (`mTau_not_p1`, by the rigidity theorem applied
  contrapositively). So, with the dilation line as the model of
  sewing plus Item 2, `(P1)` is not derivable from sewing plus
  Item 2: on the Item-2 line `(P1)` fails at every `τ ≠ 0`, the
  same twist-breaking anchor as `(A1)`, Item 3 reality, and hybrid
  positivity plus `(★)` (lanes 5, 16, 18: the hybrid bottom crosses
  zero at window `L ≈ 2.60` for `τ = 1`, and the whole-window margin
  at `L = log 3⁻` is `≈ 1.04 × 10⁻³`). The failure is pure phase
  rotation, not smallness: the Cesàro mean of `mTau τ` is
  `N ^ (iτ) / (1 + iτ) + o(1)`, of modulus tending to
  `1 / √(1 + τ²)` (lane note, integral comparison; at `τ = 1` the
  mean at `N = 10⁵` has modulus `0.70711` and the means at `N` and
  `e^π N` are at distance `≈ √2`). Every weakening of `(P1)` to a
  modulus or subsequential statement therefore admits `mTau τ`;
  convergence itself is the anchor.

Controls, each hypothesis load-bearing against a distinct model:
dropping `(P1)` leaves `mTau τ` (`mTau_not_p1`) and also `invSeq`
(`n ↦ 1/n`), which is completely multiplicative, satisfies `(A0)`,
and has Cesàro mean tending to `0` (`invSeq_not_p1`), so the nonzero
limit in `(P1)` is essential; dropping `(A0)` leaves `flipSeq`
(`flipSeq_not_a0`), whose Cesàro mean tends to `1/3` (lane note);
dropping `(M)` leaves the constant sequence `-1`, which satisfies
`(A0)` and `(P1)` (`constNeg_a0_p1_not_compMult`). The real shift
`F_θ` at `θ = 1` is `invSeq`, killed by `(P1)` with limit `0` and by
unitarity; in the framework's reading Davenport–Heilbronn is killed by `(M)`
at `6 = 2 * 3` (lane note).

Exact scope. Sequence-level Cesàro conditions read through the
weighted shift; no sewing operator, Dirichlet series, or pole is
constructed, and `(P1)` is priced, not derived. `s = Δ` regardless;
this is the mechanism layer.
-/

namespace GppECorrA0P1

open Filter Topology GppAdditiveCoupling

/-- Average variation `(1/N) ∑_{n<N} ‖α (n+2) - α (n+1)‖`. -/
noncomputable def avgVar (α : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖) / N

/-- Cesàro mean `(1/N) ∑_{n<N} α (n+1)`. -/
noncomputable def cesaroMean (α : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, α (n + 1)) / N

/-- `(A0)`: Cesàro-compact shift commutator, average variation tends to `0`. -/
def A0 (α : ℕ → ℂ) : Prop :=
  Tendsto (avgVar α) atTop (𝓝 0)

/-- `(P1)`: nonzero `s = 1` pole face, Cesàro mean tends to a nonzero limit. -/
def P1 (α : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, L ≠ 0 ∧ Tendsto (cesaroMean α) atTop (𝓝 L)

/-! ### `(A0)` from the compact, Hilbert–Schmidt and trace-class rungs -/

/-- The compact rung implies `(A0)`: if the shift differences tend to `0`,
their Cesàro average tends to `0`. -/
theorem a0_of_tendsto_zero_diff {α : ℕ → ℂ}
    (h : Tendsto (fun n : ℕ => ‖α (n + 2) - α (n + 1)‖) atTop (𝓝 0)) :
    A0 α := by
  have hc := h.cesaro
  refine hc.congr (fun N => ?_)
  simp only [avgVar, div_eq_inv_mul]

/-- Trace class `(A1)` implies `(A0)`. -/
theorem a0_of_traceClass {α : ℕ → ℂ} (h : TraceClassShiftComm α) : A0 α :=
  a0_of_tendsto_zero_diff h.tendsto_atTop_zero

/-- Hilbert–Schmidt `𝔖₂` implies `(A0)`: square-summable differences tend
to `0`, and the compact rung applies. This is the rung sewing plus Item 2
lands on. -/
theorem a0_of_hilbertSchmidt {α : ℕ → ℂ} (h : HilbertSchmidtShiftComm α) :
    A0 α := by
  apply a0_of_tendsto_zero_diff
  have h2 : Tendsto (fun n : ℕ => ‖α (n + 2) - α (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    h.tendsto_atTop_zero
  have hs : Tendsto (fun n : ℕ => Real.sqrt (‖α (n + 2) - α (n + 1)‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs

/-- Squared rate for `(A0)` from Hilbert–Schmidt, by Cauchy–Schwarz on the
finite window: `avgVar α N ^ 2 ≤ (∑' n, ‖α (n+2) - α (n+1)‖ ^ 2) / N`. -/
theorem avgVar_sq_le_of_hilbertSchmidt {α : ℕ → ℂ}
    (h : HilbertSchmidtShiftComm α) {N : ℕ} (hN : 1 ≤ N) :
    avgVar α N ^ 2 ≤ (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs : (∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖) ^ 2
      ≤ N * ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ => (1 : ℝ)) (fun n => ‖α (n + 2) - α (n + 1)‖)
    simpa using h
  have htsum : ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ ^ 2
      ≤ ∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2 :=
    h.sum_le_tsum _ (fun n _ => by positivity)
  rw [avgVar, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  calc (∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖) ^ 2
      ≤ N * ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ ^ 2 := hcs
    _ ≤ N * ∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htsum hN'.le
    _ = (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2) / N * (N : ℝ) ^ 2 := by
        field_simp

/-- The dilation line satisfies `(A0)` at every centre: `(A0)` does not
separate `τ`. -/
theorem mTau_a0 (τ : ℝ) : A0 (mTau τ) :=
  a0_of_hilbertSchmidt (mTau_hilbertSchmidt τ)

/-! ### The finite-window bound and `(M) + (A0) + (P1)` rigidity -/

/-- Telescoping: the norm of a difference is at most the sum of the
consecutive difference norms. -/
theorem norm_sub_le_sum_range_diff (α : ℕ → ℂ) (a k : ℕ) :
    ‖α (a + k) - α a‖ ≤ ∑ j ∈ Finset.range k, ‖α (a + j + 1) - α (a + j)‖ := by
  have h := Finset.sum_range_sub (fun i => α (a + i)) k
  simp only [add_zero] at h
  have hnorm : ‖α (a + k) - α a‖
      ≤ ∑ j ∈ Finset.range k, ‖α (a + (j + 1)) - α (a + j)‖ := by
    rw [← h]
    exact norm_sum_le _ _
  refine hnorm.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [show a + (j + 1) = a + j + 1 by ring]

/-- Block comparison, by induction on the number of blocks: the sum over
`m * N` terms differs from `m` times the sum over the multiples of `m`
by at most `m ^ 2` times the cumulative variation. The constant is not
sharp and does not matter. -/
theorem norm_sum_sub_mul_sum_le (α : ℕ → ℂ) (m N : ℕ) :
    ‖(∑ j ∈ Finset.range (m * N), α (j + 1))
        - (m : ℂ) * ∑ k ∈ Finset.range N, α (m * (k + 1))‖
      ≤ (m : ℝ) ^ 2 * ∑ j ∈ Finset.range (m * N), ‖α (j + 2) - α (j + 1)‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : m * (N + 1) = m * N + m := by ring
    have hblock : ‖(∑ r ∈ Finset.range m, α (m * N + r + 1))
          - (m : ℂ) * α (m * (N + 1))‖
        ≤ (m : ℝ) ^ 2 * ∑ r ∈ Finset.range m, ‖α (m * N + r + 2) - α (m * N + r + 1)‖ := by
      have hconst : (m : ℂ) * α (m * (N + 1))
          = ∑ r ∈ Finset.range m, α (m * N + m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 2
      rw [hconst, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range m,
          ‖α (m * N + r + 1) - α (m * N + m)‖
            ≤ m * ∑ j ∈ Finset.range m, ‖α (m * N + j + 2) - α (m * N + j + 1)‖ := by
        intro r hr
        rw [Finset.mem_range] at hr
        have htele := norm_sub_le_sum_range_diff α (m * N + r + 1) (m - (r + 1))
        have hidx : m * N + r + 1 + (m - (r + 1)) = m * N + m := by omega
        rw [hidx, norm_sub_rev] at htele
        refine htele.trans ?_
        calc ∑ j ∈ Finset.range (m - (r + 1)),
              ‖α (m * N + r + 1 + j + 1) - α (m * N + r + 1 + j)‖
            ≤ ∑ _j ∈ Finset.range (m - (r + 1)),
                ∑ j' ∈ Finset.range m, ‖α (m * N + j' + 2) - α (m * N + j' + 1)‖ := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_range] at hj
              have hsingle := Finset.single_le_sum
                (f := fun j' => ‖α (m * N + j' + 2) - α (m * N + j' + 1)‖)
                (fun j' _ => norm_nonneg _) (Finset.mem_range.2 (show r + j < m by omega))
              convert hsingle using 3 <;> ring
          _ = (m - (r + 1) : ℕ)
                * ∑ j' ∈ Finset.range m, ‖α (m * N + j' + 2) - α (m * N + j' + 1)‖ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ m * ∑ j' ∈ Finset.range m, ‖α (m * N + j' + 2) - α (m * N + j' + 1)‖ := by
              apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun j' _ => norm_nonneg _)
              exact_mod_cast Nat.sub_le m (r + 1)
      calc ∑ r ∈ Finset.range m, ‖α (m * N + r + 1) - α (m * N + m)‖
          ≤ ∑ _r ∈ Finset.range m,
              (m : ℝ) * ∑ j ∈ Finset.range m, ‖α (m * N + j + 2) - α (m * N + j + 1)‖ :=
            Finset.sum_le_sum hterm
        _ = (m : ℝ) ^ 2
              * ∑ j ∈ Finset.range m, ‖α (m * N + j + 2) - α (m * N + j + 1)‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hsum : (∑ j ∈ Finset.range (m * (N + 1)), α (j + 1))
          - (m : ℂ) * ∑ k ∈ Finset.range (N + 1), α (m * (k + 1))
        = ((∑ j ∈ Finset.range (m * N), α (j + 1))
            - (m : ℂ) * ∑ k ∈ Finset.range N, α (m * (k + 1)))
          + ((∑ r ∈ Finset.range m, α (m * N + r + 1))
            - (m : ℂ) * α (m * (N + 1))) := by
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      abel
    have hvar : ∑ j ∈ Finset.range (m * (N + 1)), ‖α (j + 2) - α (j + 1)‖
        = (∑ j ∈ Finset.range (m * N), ‖α (j + 2) - α (j + 1)‖)
          + ∑ r ∈ Finset.range m, ‖α (m * N + r + 2) - α (m * N + r + 1)‖ := by
      rw [hsplit, Finset.sum_range_add]
    rw [hsum, hvar]
    refine (norm_add_le _ _).trans ?_
    convert add_le_add ih hblock using 1
    ring

/-- **Finite-window bound.** Under `(M)`, the Cesàro mean at `m * N`
differs from `α m` times the Cesàro mean at `N` by at most
`m ^ 2 * avgVar α (m * N)`. -/
theorem norm_cesaroMean_sub_le {α : ℕ → ℂ} (hM : CompMult α)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ‖cesaroMean α (m * N) - α m * cesaroMean α N‖
      ≤ (m : ℝ) ^ 2 * avgVar α (m * N) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmult : ∑ k ∈ Finset.range N, α (m * (k + 1))
      = α m * ∑ k ∈ Finset.range N, α (k + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hM.2 m (k + 1) hm (Nat.succ_pos k)
  have hdiff : cesaroMean α (m * N) - α m * cesaroMean α N
      = ((∑ j ∈ Finset.range (m * N), α (j + 1))
          - (m : ℂ) * ∑ k ∈ Finset.range N, α (m * (k + 1))) / (m * N : ℕ) := by
    rw [cesaroMean, cesaroMean, hmult]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp
  rw [hdiff, norm_div, Complex.norm_natCast, avgVar, ← mul_div_assoc]
  gcongr
  exact norm_sum_sub_mul_sum_le α m N

/-- **`(M) + (A0) + (P1)` rigidity** (Heart, Week 29). Complete
multiplicativity, Cesàro-compactness and a nonzero Cesàro mean force
`α ≡ 1` on positives, with no unimodularity and no trace class. -/
theorem eq_one_of_compMult_a0_p1 {α : ℕ → ℂ} (hM : CompMult α)
    (hA0 : A0 α) (hP1 : P1 α) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  obtain ⟨L, hL, hlim⟩ := hP1
  intro m hm
  have hsub : Tendsto (fun N : ℕ => cesaroMean α (m * N)) atTop (𝓝 L) :=
    hlim.comp (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hm) tendsto_id)
  have hmul : Tendsto (fun N : ℕ => α m * cesaroMean α N) atTop (𝓝 (α m * L)) :=
    hlim.const_mul (α m)
  have hdiff : Tendsto (fun N : ℕ => cesaroMean α (m * N) - α m * cesaroMean α N)
      atTop (𝓝 (L - α m * L)) := hsub.sub hmul
  have hbound : Tendsto (fun N : ℕ => (m : ℝ) ^ 2 * avgVar α (m * N))
      atTop (𝓝 0) := by
    have h := hA0.comp
      (tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hm) tendsto_id)
    simpa using h.const_mul ((m : ℝ) ^ 2)
  have hnorm : Tendsto
      (fun N : ℕ => ‖cesaroMean α (m * N) - α m * cesaroMean α N‖)
      atTop (𝓝 ‖L - α m * L‖) := hdiff.norm
  have hzero : ‖L - α m * L‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_tendsto_of_tendsto hnorm hbound
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact norm_cesaroMean_sub_le hM hm hN
  have hEq : L - α m * L = 0 := norm_eq_zero.1 hzero
  have : α m * L = L := by rw [sub_eq_zero] at hEq; exact hEq.symm
  exact mul_right_cancel₀ hL (by rw [this, one_mul])

/-! ### `(P1)` is the anchor: the dilation line fails it -/

/-- **`(P1)` is not derivable from sewing plus Item 2.** The dilation line
satisfies `(M)`, unimodularity and `(A0)` and fails `(P1)` at every
nonzero centre, so `(P1)` fails at every nonzero centre of the Item-2
line. -/
theorem mTau_not_p1 {τ : ℝ} (hτ : τ ≠ 0) : ¬ P1 (mTau τ) := by
  intro hP1
  obtain ⟨hM, -, m, hm, hne⟩ := mTau_compMult_unimodular_not_one hτ
  exact hne (eq_one_of_compMult_a0_p1 hM (mTau_a0 τ) hP1 m hm)

/-! ### Controls -/

/-- The prime-2 flip `(-1) ^ v₂(n)`, the completely multiplicative
extension of `α 2 = -1`, `α p = 1` at odd primes. -/
noncomputable def flipSeq (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n.factorization 2)

/-- The flip is completely multiplicative. -/
theorem flipSeq_compMult : CompMult flipSeq := by
  refine ⟨by simp [flipSeq], fun m n hm hn => ?_⟩
  simp only [flipSeq, Nat.factorization_mul (by omega : m ≠ 0) (by omega : n ≠ 0),
    Finsupp.add_apply, pow_add]

/-- The flip is unimodular. -/
theorem flipSeq_unimodular : Unimodular flipSeq := by
  intro n _
  simp [flipSeq]

/-- The flip at `2` is `-1`. -/
theorem flipSeq_two : flipSeq 2 = -1 := by
  simp [flipSeq, Nat.Prime.factorization_self Nat.prime_two]

/-- The flip at an odd index is `1`. -/
theorem flipSeq_of_odd {n : ℕ} (hn : ¬ 2 ∣ n) : flipSeq n = 1 := by
  simp [flipSeq, Nat.factorization_eq_zero_of_not_dvd hn]

/-- The flip at `4k + 2` is `-1`: exactly one factor of `2`. -/
theorem flipSeq_four_mul_add_two (k : ℕ) : flipSeq (4 * k + 2) = -1 := by
  have hfact : (4 * k + 2).factorization 2 = 1 := by
    have heq : 4 * k + 2 = 2 * (2 * k + 1) := by ring
    rw [heq, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1)]
  simp [flipSeq, hfact]

/-- **`(A0)` is not derivable from the four faces alone.** The flip is
completely multiplicative and unimodular, a model of the sewing algebra,
and its average variation is at least `1/2` along `N = 4K`, so `(A0)`
fails. The exact average-variation limit is `4/3` (lane note). -/
theorem flipSeq_not_a0 : ¬ A0 flipSeq := by
  intro hA0
  have hsub : Tendsto (fun K : ℕ => avgVar flipSeq (4 * K)) atTop (𝓝 0) :=
    hA0.comp (tendsto_atTop_mono (fun K => Nat.le_mul_of_pos_left K (by norm_num)) tendsto_id)
  have hge : ∀ K : ℕ, 1 ≤ K → (1 : ℝ) / 2 ≤ avgVar flipSeq (4 * K) := by
    intro K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hsum : (2 : ℝ) * K
        ≤ ∑ n ∈ Finset.range (4 * K), ‖flipSeq (n + 2) - flipSeq (n + 1)‖ := by
      have himg : ∑ k ∈ Finset.range K, ‖flipSeq (4 * k + 2) - flipSeq (4 * k + 1)‖
          ≤ ∑ n ∈ Finset.range (4 * K), ‖flipSeq (n + 2) - flipSeq (n + 1)‖ := by
        rw [← Finset.sum_image (s := Finset.range K) (g := fun k => 4 * k)
          (f := fun n => ‖flipSeq (n + 2) - flipSeq (n + 1)‖)
          (fun a _ b _ hab => by dsimp only at hab; omega)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_image, Finset.mem_range] at hn ⊢
          obtain ⟨k, hk, rfl⟩ := hn
          omega
        · intro n _ _
          exact norm_nonneg _
      refine himg.trans_eq' ?_
      rw [Finset.sum_congr rfl (g := fun _ => (2 : ℝ)) ?_]
      · simp [Finset.sum_const, Finset.card_range]
        ring
      · intro k _
        rw [flipSeq_four_mul_add_two k, flipSeq_of_odd (by omega : ¬ 2 ∣ 4 * k + 1)]
        norm_num
    rw [avgVar, le_div_iff₀ (by positivity : (0 : ℝ) < (4 * K : ℕ))]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hsub
    (eventually_atTop.2 ⟨1, fun K hK => hge K hK⟩)
  norm_num at hlim

/-- The real shift at `θ = 1`: `n ↦ 1 / n`. -/
noncomputable def invSeq (n : ℕ) : ℂ :=
  ((n : ℝ)⁻¹ : ℂ)

/-- `invSeq` is completely multiplicative. -/
theorem invSeq_compMult : CompMult invSeq := by
  refine ⟨by simp [invSeq], fun m n hm hn => ?_⟩
  simp only [invSeq, Nat.cast_mul]
  push_cast
  ring

/-- `invSeq` satisfies `(A0)`: its differences tend to `0`. -/
theorem invSeq_a0 : A0 invSeq := by
  have hnorm : ∀ k : ℕ, ‖invSeq k‖ = 1 / (k : ℝ) := by
    intro k
    simp [invSeq]
  apply a0_of_tendsto_zero_diff
  refine squeeze_zero (g := fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)))
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · calc ‖invSeq (n + 2) - invSeq (n + 1)‖
        ≤ ‖invSeq (n + 2)‖ + ‖invSeq (n + 1)‖ := norm_sub_le _ _
      _ = 1 / ((n + 2 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by rw [hnorm, hnorm]
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hle : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
            apply one_div_le_one_div_of_le h1
            push_cast
            linarith
          have heq : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) := by
            push_cast
            ring_nf
          rw [heq]
          linarith
  · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)

/-- The Cesàro mean of `invSeq` tends to `0`: the nonzero limit in `(P1)`
is essential, and the real shift is killed by `(P1)` with limit `0`. -/
theorem invSeq_cesaroMean_tendsto_zero :
    Tendsto (cesaroMean invSeq) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => one_div _)
  have hterm : Tendsto (fun n : ℕ => invSeq (n + 1)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    refine h.congr' ?_
    filter_upwards with n
    simp [invSeq]
  have hc := hterm.cesaro_smul
  refine hc.congr' ?_
  filter_upwards with N
  by_cases hN : N = 0
  · simp [hN, cesaroMean]
  · rw [cesaroMean, div_eq_inv_mul, Complex.real_smul]
    congr 1
    push_cast
    rfl

/-- `invSeq` fails `(P1)`. -/
theorem invSeq_not_p1 : ¬ P1 invSeq := by
  rintro ⟨L, hL, hlim⟩
  exact hL (tendsto_nhds_unique hlim invSeq_cesaroMean_tendsto_zero)

/-- Dropping `(M)`: the constant sequence `-1` satisfies `(A0)` and `(P1)`
and is not completely multiplicative. -/
theorem constNeg_a0_p1_not_compMult :
    A0 (fun _ => -1) ∧ P1 (fun _ => -1) ∧ ¬ CompMult (fun _ => -1) := by
  refine ⟨?_, ⟨-1, by norm_num, ?_⟩, fun h => by have h1 := h.1; norm_num at h1⟩
  · apply a0_of_tendsto_zero_diff
    simp
  · have hmean : ∀ N : ℕ, 1 ≤ N → cesaroMean (fun _ => -1) N = -1 := by
      intro N hN
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [cesaroMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    exact tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨1, fun N hN => (hmean N hN).symm⟩)

/-- **Pricing package.** `(A0)` is sewing-side given Item 2
(Hilbert–Schmidt implies it, the dilation line satisfies it) but is not
a consequence of the four faces alone (the flip, completely
multiplicative and unimodular, fails it); `(P1)` is the anchor (the
dilation line fails it at every nonzero centre, so on the Item-2 line
`(P1)` is exactly `τ = 0`); and `(M) + (A0) + (P1)` rigidity holds with
each hypothesis load-bearing against `mTau`, `flipSeq`/`invSeq`, and
the constant `-1` respectively. -/
theorem a0p1_pricing_package {τ : ℝ} (hτ : τ ≠ 0) :
    (∀ α : ℕ → ℂ, HilbertSchmidtShiftComm α → A0 α)
      ∧ A0 (mTau τ) ∧ ¬ P1 (mTau τ)
      ∧ CompMult flipSeq ∧ Unimodular flipSeq ∧ ¬ A0 flipSeq
      ∧ CompMult invSeq ∧ A0 invSeq ∧ ¬ P1 invSeq
      ∧ (∀ α : ℕ → ℂ, CompMult α → A0 α → P1 α → ∀ m : ℕ, 1 ≤ m → α m = 1) :=
  ⟨fun _ h => a0_of_hilbertSchmidt h, mTau_a0 τ, mTau_not_p1 hτ,
    flipSeq_compMult, flipSeq_unimodular, flipSeq_not_a0,
    invSeq_compMult, invSeq_a0, invSeq_not_p1,
    fun _ hM hA0 hP1 => eq_one_of_compMult_a0_p1 hM hA0 hP1⟩

#print axioms GppECorrA0P1.a0_of_hilbertSchmidt
#print axioms GppECorrA0P1.avgVar_sq_le_of_hilbertSchmidt
#print axioms GppECorrA0P1.norm_cesaroMean_sub_le
#print axioms GppECorrA0P1.eq_one_of_compMult_a0_p1
#print axioms GppECorrA0P1.mTau_not_p1
#print axioms GppECorrA0P1.flipSeq_not_a0
#print axioms GppECorrA0P1.invSeq_not_p1
#print axioms GppECorrA0P1.constNeg_a0_p1_not_compMult
#print axioms GppECorrA0P1.a0p1_pricing_package

end GppECorrA0P1
