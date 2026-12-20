import GppVerify.RiemannHypothesis.ECorrA0P1Derivation
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The logarithmic-mean variant `(P1log)` of the `s = 1` pole face

Lane 22 of the `e_corr` continuation, stacked on lane 19
(`ECorrA0P1Derivation`). Lane 19 left the logarithmic mean

* `(P1log)`: `(1 / log N) ∑_{n<N} α (n+1) / (n+1)` tends to a nonzero
  limit `L`

open, noting that the weights `1/n` appear to break Heart's block
comparison by a factor `1/m`. They do not. A block of `m` consecutive
terms at height `mk` carries total logarithmic weight
`m * (1 / (mk)) = 1 / k`, exactly the weight of the `k`-th term of the
unscaled sum, so the block comparison survives in logarithmic form
(`norm_logSum_sub_le`): the error is `m^3` times the *weighted*
variation `∑ ‖α (n+2) - α (n+1)‖ / (n+1)` plus a convergent
denominator error `∑ m^2 / (mk+1)^2`. The right companion hypothesis is
therefore

* `(A0log)`: `(1 / log N) ∑_{n<N} ‖α (n+2) - α (n+1)‖ / (n+1) → 0`,

which the lane note compares with lane 19's `(A0)` as a sequence
condition (it proves `(A0) → (A0log)` by Abel summation and records
that the converse fails for variation concentrated on sparse blocks;
neither comparison is formalised in this module), and which is
supplied by sewing with room to spare: the Hilbert–Schmidt rung gives weighted
variation `O(1)`, not merely `o(log N)`, by Cauchy–Schwarz against
`∑ 1/(n+1)^2` (`a0log_of_hilbertSchmidt`). In particular the dilation
line satisfies `(A0log)` at every centre (`mTau_a0log`).

Rigidity is then elementary, with no Tauberian input: under `(M)`,
`(U)` and `(A0log)`, if `α m ≠ 1` for some `m ≥ 1` then the
logarithmic mean tends to `0`
(`tendsto_logMean_zero_of_ne_one`), so `(M) + (U) + (A0log) + (P1log)`
forces `α ≡ 1` on positives
(`eq_one_of_compMult_unimodular_a0log_p1log`). Even
`limsup |logMean| > 0` would pin (lane note); convergence to a nonzero
limit is more than enough. Given the lane note's implication
`(A0) → (A0log)`, this settles lane 19's open variant under
`(M) + (U) + (A0)` as well.

But `(P1log)` is not derivable from sewing plus Item 2, for the same
reason `(P1)` is not: it is the anchor in logarithmic form. The
dilation line satisfies `(M)`, `(U)`, Hilbert–Schmidt and `(A0log)`
and fails `(P1log)` at every `τ ≠ 0` (`mTau_not_p1log`). Quantitatively
(lane note, integral comparison) its logarithmic sum is bounded,
`∑_{n≤N} n^{-1+iτ} = ζ(1-iτ) + N^{iτ}/(iτ) + o(1)`, so the
logarithmic mean tends to `0` at rate `O(1/log N)` — at `τ = 1` its
modulus is `0.16982` at `N = 10^3` and `0.04507` at `N = 10^5` —
whereas the Cesàro mean rotates at modulus `1/√(1+τ²)`. On the Item-2
line `(P1log)` fails at every `τ ≠ 0` (`mTau_not_p1log`); in the
lane note's reading the pole of the twisted Dirichlet series sits at
`1 + iτ` and `(P1log)` is the residue statement at `s = 1`. Sewing supplies the Tauberian side condition
`(A0log)` (indeed `O(1)` weighted variation) but not the pole's
address; multiplicative slow oscillation, Wiener–Ikehara boundary
input, and the pole face are priced in the lane note, and each is the
same twist-breaking anchor as `(P1)`, `(A1)` and Item 3.

Controls: dropping `(P1log)` leaves `mTau τ` and `invSeq`
(`n ↦ 1/n`, logarithmic mean tending to `0`,
`invSeq_logMean_tendsto_zero`), so the nonzero limit is essential;
dropping `(A0log)` leaves the prime-2 flip, completely multiplicative
and unimodular with weighted variation at least `1/4` of `log N` along
`N = 4K` (`flipSeq_not_a0log`; exact ratio `4/3`, and its logarithmic
mean tends to `1/3`, lane note); dropping `(M)` leaves the constant
sequence `-1`, satisfying `(A0log)` and `(P1log)` with limit `-1`
(`constNeg_a0log_p1log_not_compMult`). The real shift `F_θ` at
`θ = 1` is `invSeq`, killed by `(P1log)` with limit `0` and by
unitarity; in the framework's reading Davenport–Heilbronn is killed by `(M)`
at `6 = 2 * 3` (lane note).

Exact scope. Sequence-level logarithmic conditions read through the
weighted shift; the `(A0) → (A0log)` implication and the quantitative
`mTau` asymptotics are proved in the lane note, while the
Hilbert–Schmidt route to `(A0log)` — the rung sewing plus Item 2
actually lands on — is formalised here. No sewing operator, Dirichlet
series, or pole is constructed, and `(P1log)` is priced, not derived.
`s = Δ` regardless; this is the mechanism layer.
-/

namespace GppECorrLogMean

open Filter Topology GppAdditiveCoupling GppECorrA0P1

/-- Logarithmic sum `∑_{n<N} α (n+1) / (n+1)`. -/
noncomputable def logSum (α : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, α (n + 1) / (n + 1 : ℕ)

/-- Logarithmic mean `(1 / log N) ∑_{n<N} α (n+1) / (n+1)`: Cesàro
averaging in logarithmic scale, with measure `dn / n`. -/
noncomputable def logMean (α : ℕ → ℂ) (N : ℕ) : ℂ :=
  logSum α N / (Real.log N : ℂ)

/-- `(P1log)`: nonzero logarithmic pole face, logarithmic mean tends to
a nonzero limit. -/
def P1log (α : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, L ≠ 0 ∧ Tendsto (logMean α) atTop (𝓝 L)

/-- Weighted variation `∑_{n<N} ‖α (n+2) - α (n+1)‖ / (n+1)`. -/
noncomputable def weightedVar (α : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ / (n + 1 : ℕ)

/-- `(A0log)`: weighted variation is `o(log N)`. Implied by the
Hilbert–Schmidt rung (`a0log_of_hilbertSchmidt`); the lane note
compares it with `(A0)`. -/
def A0log (α : ℕ → ℂ) : Prop :=
  Tendsto (fun N : ℕ => weightedVar α N / Real.log N) atTop (𝓝 0)

theorem weightedVar_nonneg (α : ℕ → ℂ) (N : ℕ) : 0 ≤ weightedVar α N :=
  Finset.sum_nonneg fun n _ => by positivity

theorem tendsto_log_natCast :
    Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_const_div_log (c : ℝ) :
    Tendsto (fun N : ℕ => c / Real.log N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_natCast

/-! ### `(A0log)` from the Hilbert–Schmidt sewing rung -/

/-- Hilbert–Schmidt `𝔖₂` implies `(A0log)` with room to spare: the
weighted variation is `O(1)`, by Cauchy–Schwarz against the convergent
`∑ 1/(n+1)^2`, hence `o(log N)`. This is the rung sewing plus Item 2
lands on (lane 2), so `(A0log)` is sewing-side given Item 2. -/
theorem a0log_of_hilbertSchmidt {α : ℕ → ℂ}
    (h : HilbertSchmidtShiftComm α) : A0log α := by
  set K : ℝ := (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2)
    * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) with hK
  have hKnn : 0 ≤ K := by
    apply mul_nonneg <;> exact tsum_nonneg fun n => by positivity
  have hbound : ∀ N : ℕ, weightedVar α N ≤ K + 1 := by
    intro N
    have hcs : (weightedVar α N) ^ 2 ≤ K := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun n => ‖α (n + 2) - α (n + 1)‖) (fun n => 1 / ((n : ℝ) + 1))
      have h2 : ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ ^ 2
          ≤ ∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ ^ 2 :=
        h.sum_le_tsum _ (fun n _ => by positivity)
      have h3 : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ^ 2
          ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
        have heq : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ^ 2
            = ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 :=
          Finset.sum_congr rfl fun n _ => by rw [one_div, inv_pow, one_div]
        rw [heq]
        exact summable_inv_sq_succ.sum_le_tsum _ (fun n _ => by positivity)
      have hw : weightedVar α N
          = ∑ n ∈ Finset.range N, ‖α (n + 2) - α (n + 1)‖ * (1 / ((n : ℝ) + 1)) := by
        rw [weightedVar]
        apply Finset.sum_congr rfl
        intro n _
        push_cast
        rw [div_eq_mul_one_div]
      rw [hw]
      refine h1.trans ?_
      apply mul_le_mul h2 h3 (Finset.sum_nonneg fun n _ => by positivity)
        (tsum_nonneg fun n => by positivity)
    by_contra hgt
    push Not at hgt
    have hw := weightedVar_nonneg α N
    nlinarith [mul_pos (sub_pos.mpr hgt)
      (show (0 : ℝ) < weightedVar α N + K + 1 by linarith)]
  refine squeeze_zero' (g := fun N : ℕ => (K + 1) / Real.log N) ?_ ?_
    (tendsto_const_div_log _)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_nonneg (weightedVar_nonneg α N) hlog.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact (div_le_div_iff₀ hlog hlog).mpr
      (mul_le_mul_of_nonneg_right (hbound N) hlog.le)

/-- The dilation line satisfies `(A0log)` at every centre: `(A0log)`
does not separate `τ`. -/
theorem mTau_a0log (τ : ℝ) : A0log (mTau τ) :=
  a0log_of_hilbertSchmidt (mTau_hilbertSchmidt τ)

/-! ### The logarithmic block comparison -/

/-- **Finite-window bound, logarithmic form.** Under `(M)` and `(U)`,
the logarithmic sum at `m * N` differs from `α m` times the
logarithmic sum at `N` by at most `m ^ 3` times the weighted
variation at `m * N` plus the convergent denominator error
`∑_{k<N} m ^ 2 / (m * k + 1) ^ 2`. The block of `m` terms at height
`mk` carries total weight `1 / k`, so the weights do not break the
comparison. Constants are crude and immaterial. -/
theorem norm_logSum_sub_le {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ‖logSum α (m * N) - α m * logSum α N‖
      ≤ (m : ℝ) ^ 3 * weightedVar α (m * N)
        + ∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2 := by
  induction N with
  | zero => simp [logSum, weightedVar]
  | succ N ih =>
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hsplit : m * (N + 1) = m * N + m := by ring
    -- The block estimate.
    have hblock : ‖(∑ r ∈ Finset.range m, α (m * N + r + 1) / (m * N + r + 1 : ℕ))
          - α m * (α (N + 1) / (N + 1 : ℕ))‖
        ≤ (m : ℝ) ^ 3
            * ∑ j ∈ Finset.range m,
                ‖α (m * N + j + 2) - α (m * N + j + 1)‖ / (m * N + j + 1 : ℕ)
          + (m : ℝ) ^ 2 / ((m : ℝ) * N + 1) ^ 2 := by
      set W : ℝ := ∑ j ∈ Finset.range m,
        ‖α (m * N + j + 2) - α (m * N + j + 1)‖ / (m * N + j + 1 : ℕ) with hW
      have hWnn : 0 ≤ W :=
        Finset.sum_nonneg fun j _ => by positivity
      have htarget : α m * (α (N + 1) / (N + 1 : ℕ))
          = ∑ _r ∈ Finset.range m, α (m * N + m) / (m * N + m : ℕ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hα : α (m * N + m) = α m * α (N + 1) := by
          have : m * N + m = m * (N + 1) := by ring
          rw [this]
          exact hM.2 m (N + 1) hm (Nat.succ_pos N)
        rw [hα]
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hN0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
        have hB : ((m * N + m : ℕ) : ℂ) = (m : ℂ) * (N + 1 : ℕ) := by
          push_cast
          ring
        rw [hB]
        field_simp
      rw [htarget, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range m,
          ‖α (m * N + r + 1) / (m * N + r + 1 : ℕ)
              - α (m * N + m) / (m * N + m : ℕ)‖
            ≤ (m : ℝ) ^ 2 * W + (m : ℝ) / ((m : ℝ) * N + 1) ^ 2 := by
        intro r hr
        rw [Finset.mem_range] at hr
        set A : ℕ := m * N + r + 1 with hA
        set B : ℕ := m * N + m with hB
        have hApos : (0 : ℝ) < A := by positivity
        have hBpos : (0 : ℝ) < B := by
          have : 0 < B := by omega
          exact_mod_cast this
        have hAB : A ≤ B := by omega
        have hdecomp : α A / (A : ℂ) - α B / (B : ℂ)
            = (α A - α B) / (A : ℂ) + α B * (1 / (A : ℂ) - 1 / (B : ℂ)) := by
          have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
          have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
          field_simp
          ring
        have hdenom : ‖(1 : ℂ) / (A : ℂ) - 1 / (B : ℂ)‖
            ≤ (m : ℝ) / ((m : ℝ) * N + 1) ^ 2 := by
          have hreal : ‖(1 : ℂ) / (A : ℂ) - 1 / (B : ℂ)‖
              = |1 / (A : ℝ) - 1 / (B : ℝ)| := by
            rw [show ((1 : ℂ) / (A : ℂ) - 1 / (B : ℂ))
                = ((1 / (A : ℝ) - 1 / (B : ℝ) : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs]
          rw [hreal]
          have hdiff : 1 / (A : ℝ) - 1 / (B : ℝ)
              = ((B : ℝ) - A) / ((A : ℝ) * B) := by
            field_simp
          have hBA : (0 : ℝ) ≤ (B : ℝ) - A :=
            sub_nonneg.mpr (by exact_mod_cast hAB)
          rw [hdiff, abs_of_nonneg (div_nonneg hBA (by positivity))]
          have hnum : (B : ℝ) - A ≤ m := by
            rw [hA, hB]
            push_cast
            have hr' : (r : ℝ) < m := by exact_mod_cast hr
            linarith
          have h1 : (m : ℝ) * N + 1 ≤ A := by
            rw [hA]; push_cast
            have : (0 : ℝ) ≤ r := by positivity
            linarith
          have h2 : (m : ℝ) * N + 1 ≤ B := by
            rw [hB]; push_cast
            have : (1 : ℝ) ≤ m := by exact_mod_cast hm
            linarith
          have hden : ((m : ℝ) * N + 1) ^ 2 ≤ (A : ℝ) * B := by
            calc ((m : ℝ) * N + 1) ^ 2
                = ((m : ℝ) * N + 1) * ((m : ℝ) * N + 1) := by ring
              _ ≤ (A : ℝ) * B :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
          exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            (mul_le_mul hnum hden (by positivity) (by positivity))
        have hvar : ‖α A - α B‖ / (A : ℝ) ≤ (m : ℝ) ^ 2 * W := by
          have htele := norm_sub_le_sum_range_diff α A (m - (r + 1))
          have hidx : A + (m - (r + 1)) = B := by omega
          rw [hidx, norm_sub_rev] at htele
          rw [div_le_iff₀ hApos]
          refine htele.trans ?_
          have hsum : ∑ j ∈ Finset.range (m - (r + 1)),
                ‖α (A + j + 1) - α (A + j)‖
              ≤ (m : ℝ) ^ 2 * W * A := by
            calc ∑ j ∈ Finset.range (m - (r + 1)),
                  ‖α (A + j + 1) - α (A + j)‖
                ≤ ∑ _j ∈ Finset.range (m - (r + 1)), (m : ℝ) * W * A := by
                  apply Finset.sum_le_sum
                  intro j hj
                  rw [Finset.mem_range] at hj
                  -- The `j`-th difference is a weighted-variation term at
                  -- index `r + j`, with denominator at most `m * A`.
                  have hsingle : ‖α (m * N + (r + j) + 2) - α (m * N + (r + j) + 1)‖
                        / (m * N + (r + j) + 1 : ℕ) ≤ W := by
                    rw [hW]
                    exact Finset.single_le_sum
                      (fun j' _ => by positivity : ∀ j' ∈ Finset.range m,
                        0 ≤ ‖α (m * N + j' + 2) - α (m * N + j' + 1)‖
                          / (m * N + j' + 1 : ℕ))
                      (Finset.mem_range.2 (by omega : r + j < m))
                  have hD : (m * N + (r + j) + 1 : ℕ) ≤ (m : ℝ) * A := by
                    rw [hA]
                    push_cast
                    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
                    have hr' : (r : ℝ) < m := by exact_mod_cast hr
                    have hj' : (j : ℝ) < m := by exact_mod_cast (by omega : j < m)
                    have hj1 : (j : ℝ) + 1 ≤ m := by
                      exact_mod_cast (by omega : j + 1 ≤ m)
                    nlinarith [mul_nonneg (sub_nonneg.mpr hm1)
                        (show (0 : ℝ) ≤ (m : ℝ) * N by positivity),
                      mul_nonneg (sub_nonneg.mpr hm1)
                        (show (0 : ℝ) ≤ (r : ℝ) by positivity)]
                  have hterm_eq : ‖α (A + j + 1) - α (A + j)‖
                      = ‖α (m * N + (r + j) + 2) - α (m * N + (r + j) + 1)‖ := by
                    have e1 : A + j + 1 = m * N + (r + j) + 2 := by
                      rw [hA]; ring
                    have e2 : A + j = m * N + (r + j) + 1 := by
                      rw [hA]; ring
                    rw [e1, e2]
                  rw [hterm_eq]
                  have hDpos : (0 : ℝ) < (m * N + (r + j) + 1 : ℕ) := by positivity
                  calc ‖α (m * N + (r + j) + 2) - α (m * N + (r + j) + 1)‖
                      = (‖α (m * N + (r + j) + 2) - α (m * N + (r + j) + 1)‖
                          / (m * N + (r + j) + 1 : ℕ))
                        * (m * N + (r + j) + 1 : ℕ) := by
                        field_simp
                    _ ≤ W * ((m : ℝ) * A) :=
                        mul_le_mul hsingle hD hDpos.le hWnn
                    _ = (m : ℝ) * W * A := by ring
              _ = (m - (r + 1) : ℕ) * ((m : ℝ) * W * A) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (m : ℝ) ^ 2 * W * A := by
                  have hle : ((m - (r + 1) : ℕ) : ℝ) ≤ m := by
                    exact_mod_cast Nat.sub_le m (r + 1)
                  have hnn : (0 : ℝ) ≤ (m : ℝ) * W * A := by positivity
                  calc ((m - (r + 1) : ℕ) : ℝ) * ((m : ℝ) * W * A)
                      ≤ (m : ℝ) * ((m : ℝ) * W * A) :=
                        mul_le_mul_of_nonneg_right hle hnn
                    _ = (m : ℝ) ^ 2 * W * A := by ring
          exact hsum
        calc ‖α A / (A : ℂ) - α B / (B : ℂ)‖
            ≤ ‖α A - α B‖ / (A : ℝ) + (m : ℝ) / ((m : ℝ) * N + 1) ^ 2 := by
              rw [hdecomp]
              refine (norm_add_le _ _).trans ?_
              apply add_le_add _ _
              · rw [norm_div, Complex.norm_natCast]
              · rw [norm_mul, hU B (by omega : 1 ≤ B), one_mul]
                exact hdenom
          _ ≤ (m : ℝ) ^ 2 * W + (m : ℝ) / ((m : ℝ) * N + 1) ^ 2 :=
              add_le_add hvar le_rfl
      calc ∑ r ∈ Finset.range m,
            ‖α (m * N + r + 1) / (m * N + r + 1 : ℕ)
              - α (m * N + m) / (m * N + m : ℕ)‖
          ≤ ∑ _r ∈ Finset.range m,
              ((m : ℝ) ^ 2 * W + (m : ℝ) / ((m : ℝ) * N + 1) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (m : ℝ) ^ 3 * W + (m : ℝ) ^ 2 / ((m : ℝ) * N + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
    -- Assemble the induction step.
    have hsum : logSum α (m * (N + 1)) - α m * logSum α (N + 1)
        = (logSum α (m * N) - α m * logSum α N)
          + ((∑ r ∈ Finset.range m, α (m * N + r + 1) / (m * N + r + 1 : ℕ))
            - α m * (α (N + 1) / (N + 1 : ℕ))) := by
      simp only [hsplit, logSum, Finset.sum_range_add, Finset.sum_range_succ,
        mul_add]
      abel
    have hvar : weightedVar α (m * (N + 1))
        = weightedVar α (m * N)
          + ∑ j ∈ Finset.range m,
              ‖α (m * N + j + 2) - α (m * N + j + 1)‖ / (m * N + j + 1 : ℕ) := by
      rw [hsplit, weightedVar, weightedVar, Finset.sum_range_add]
    rw [hsum, hvar, Finset.sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add ih hblock
    refine this.trans_eq ?_
    ring

/-- The logarithmic sum grows by at most `m` over a multiplicative
window `[N, mN]` under `(U)`: each of the `(m-1)N` new terms has
modulus at most `1 / (N+1)`. -/
theorem norm_logSum_sub_logSum_le {α : ℕ → ℂ} (hU : Unimodular α)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ‖logSum α (m * N) - logSum α N‖ ≤ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsplit : (m' + 1) * N = N + m' * N := by ring
  have hsum : logSum α ((m' + 1) * N) - logSum α N
      = ∑ j ∈ Finset.range (m' * N), α (N + j + 1) / (N + j + 1 : ℕ) := by
    rw [hsplit, logSum, logSum, Finset.sum_range_add]
    abel
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (m' * N), ‖α (N + j + 1) / (N + j + 1 : ℕ)‖
      ≤ ∑ _j ∈ Finset.range (m' * N), (1 : ℝ) / (N + 1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_div, Complex.norm_natCast, hU _ (by omega : 1 ≤ N + j + 1)]
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have : (0 : ℝ) ≤ j := by positivity
        linarith
    _ = (m' * N : ℕ) * (1 / ((N : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (m' + 1 : ℕ) := by
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        push_cast
        have hN : (0 : ℝ) ≤ N := by positivity
        have hm' : (0 : ℝ) ≤ m' := by positivity
        nlinarith

/-! ### Rigidity: `(M) + (U) + (A0log) + (P1log)` -/

/-- Weighted variation at the dilated window is still `o(log N)`:
`log (mN) ≤ 2 log N` once `N ≥ m`. -/
theorem weightedVar_mul_div_log_tendsto {α : ℕ → ℂ} (hA : A0log α)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ => weightedVar α (m * N) / Real.log N)
      atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ => weightedVar α (m * N) / Real.log ((m * N : ℕ) : ℝ))
      atTop (𝓝 0) :=
    hA.comp (tendsto_atTop_mono
      (fun N => Nat.le_mul_of_pos_left N hm) tendsto_id)
  refine squeeze_zero' (g := fun N : ℕ =>
    2 * (weightedVar α (m * N) / Real.log ((m * N : ℕ) : ℝ))) ?_ ?_
    (by simpa using hsub.const_mul 2)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_nonneg (weightedVar_nonneg α _) hlog.le
  · filter_upwards [eventually_ge_atTop (max m 2)] with N hN
    have hNm : m ≤ N := le_trans (le_max_left m 2) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right m 2) hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hmN : 2 ≤ m * N := by
      calc 2 ≤ 1 * N := by omega
        _ ≤ m * N := Nat.mul_le_mul_right N hm
    have hlogmN : 0 < Real.log ((m * N : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m * N))
    have hle : Real.log ((m * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
      have h1 : Real.log ((m * N : ℕ) : ℝ) ≤ Real.log ((N * N : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.mul_le_mul_right N hNm
      have h2 : Real.log ((N : ℝ) * N) = 2 * Real.log N := by
        rw [Real.log_mul (by positivity) (by positivity)]
        ring
      refine h1.trans_eq ?_
      push_cast
      exact h2
    rw [div_le_iff₀ hlog]
    calc weightedVar α (m * N)
        = (weightedVar α (m * N) / Real.log ((m * N : ℕ) : ℝ)) * Real.log ((m * N : ℕ) : ℝ) := by
          field_simp
      _ ≤ (weightedVar α (m * N) / Real.log ((m * N : ℕ) : ℝ)) * (2 * Real.log N) :=
          mul_le_mul_of_nonneg_left hle
            (div_nonneg (weightedVar_nonneg α _) hlogmN.le)
      _ = 2 * (weightedVar α (m * N) / Real.log ((m * N : ℕ) : ℝ)) * Real.log N := by
          ring

/-- The denominator error in the finite-window bound is bounded, hence
`o(log N)` after division. -/
theorem denomErr_div_log_tendsto (m : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2)
        / Real.log N) atTop (𝓝 0) := by
  set C : ℝ := ∑' k : ℕ, (m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) with hC
  have hsumm : Summable (fun k : ℕ => (m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) :=
    summable_inv_sq_succ.mul_left _
  have hbound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2 ≤ C := by
    intro N
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (hsumm.sum_le_tsum _ (fun k _ => by positivity))
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      have hden : ((k : ℝ) + 1) ^ 2 ≤ ((m : ℝ) * k + 1) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have hk : (0 : ℝ) ≤ k := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hk]
      rw [div_le_iff₀ (by positivity)]
      calc (m : ℝ) ^ 2
          ≤ (m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) * ((m : ℝ) * k + 1) ^ 2 := by
            rw [mul_assoc]
            apply le_mul_of_one_le_right (by positivity)
            rw [show (1 / ((k : ℝ) + 1) ^ 2) * ((m : ℝ) * k + 1) ^ 2
                = ((m : ℝ) * k + 1) ^ 2 / ((k : ℝ) + 1) ^ 2 by ring]
            exact (one_le_div (by positivity)).mpr hden
        _ = (m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) * ((m : ℝ) * k + 1) ^ 2 :=
            rfl
  refine squeeze_zero' (g := fun N : ℕ => C / Real.log N) ?_ ?_
    (tendsto_const_div_log C)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_nonneg (Finset.sum_nonneg fun k _ => by positivity) hlog.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact (div_le_div_iff₀ hlog hlog).mpr
      (mul_le_mul_of_nonneg_right (hbound N) hlog.le)

/-- **Logarithmic rigidity, contrapositive form.** Under `(M)`, `(U)`
and `(A0log)`, a single index `m ≥ 1` with `α m ≠ 1` already forces
the logarithmic mean to `0`. In particular `limsup |logMean| > 0`
would pin `α ≡ 1`; `(P1log)` is more than enough. No Tauberian input
is used: the block comparison plus the `O(m)` growth of the
logarithmic sum over `[N, mN]`. -/
theorem tendsto_logMean_zero_of_ne_one {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α) (hA : A0log α) {m : ℕ} (hm : 1 ≤ m)
    (hne : α m ≠ 1) :
    Tendsto (logMean α) atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ, ‖(1 - α m) * logSum α N‖
      ≤ (m : ℝ) ^ 3 * weightedVar α (m * N)
        + (∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2)
        + m := by
    intro N
    have heq : (1 - α m) * logSum α N
        = (logSum α N - logSum α (m * N))
          + (logSum α (m * N) - α m * logSum α N) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖logSum α N - logSum α (m * N)‖ ≤ m := by
      rw [norm_sub_rev]
      exact norm_logSum_sub_logSum_le hU hm N
    have h2 := norm_logSum_sub_le hM hU hm N
    linarith [add_le_add h1 h2]
  have hdiff : Tendsto
      (fun N : ℕ => ((1 - α m) * logSum α N) / (Real.log N : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ =>
      (m : ℝ) ^ 3 * (weightedVar α (m * N) / Real.log N)
        + (∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2)
            / Real.log N
        + (m : ℝ) / Real.log N) ?_ ?_ ?_
    · filter_upwards with N
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hlog : 0 < Real.log N :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hnorm : ‖((1 - α m) * logSum α N) / (Real.log N : ℂ)‖
          = ‖(1 - α m) * logSum α N‖ / Real.log N := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlog]
      rw [hnorm, div_le_iff₀ hlog]
      have := hbound N
      have hdiv : ((m : ℝ) ^ 3 * (weightedVar α (m * N) / Real.log N)
            + (∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2)
                / Real.log N
            + (m : ℝ) / Real.log N) * Real.log N
          = (m : ℝ) ^ 3 * weightedVar α (m * N)
            + (∑ k ∈ Finset.range N, (m : ℝ) ^ 2 / ((m : ℝ) * k + 1) ^ 2)
            + m := by
        field_simp
      rw [hdiv]
      exact this
    · have ht := ((weightedVar_mul_div_log_tendsto hA hm).const_mul
          ((m : ℝ) ^ 3)).add
          ((denomErr_div_log_tendsto m).add (tendsto_const_div_log m))
      simpa [add_assoc] using ht
  have hne' : (1 : ℂ) - α m ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h0 : Tendsto
      (fun N : ℕ => (((1 - α m) * logSum α N) / (Real.log N : ℂ))
        / (1 - α m)) atTop (𝓝 0) := by
    simpa using hdiff.div_const (1 - α m)
  refine h0.congr (fun N => ?_)
  rw [logMean]
  field_simp

/-- **`(M) + (U) + (A0log) + (P1log)` rigidity.** Complete
multiplicativity, unimodularity, weighted variation `o(log N)` and a
nonzero logarithmic mean force `α ≡ 1` on positives. Since `(A0)`
implies `(A0log)` (lane note, Abel summation), the same holds under
lane 19's `(A0)`, settling its open logarithmic variant. -/
theorem eq_one_of_compMult_unimodular_a0log_p1log {α : ℕ → ℂ}
    (hM : CompMult α) (hU : Unimodular α) (hA : A0log α)
    (hP : P1log α) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  obtain ⟨L, hL, hlim⟩ := hP
  intro m hm
  by_contra hne
  exact hL (tendsto_nhds_unique hlim
    (tendsto_logMean_zero_of_ne_one hM hU hA hm hne))

/-- **`(P1log)` is not derivable from sewing plus Item 2.** The
dilation line satisfies `(M)`, unimodularity and `(A0log)` and fails
`(P1log)` at every nonzero centre: the same anchor as `(P1)`, in
logarithmic form. -/
theorem mTau_not_p1log {τ : ℝ} (hτ : τ ≠ 0) : ¬ P1log (mTau τ) := by
  intro hP
  obtain ⟨hM, hU, m, hm, hne⟩ := mTau_compMult_unimodular_not_one hτ
  exact hne (eq_one_of_compMult_unimodular_a0log_p1log hM hU
    (mTau_a0log τ) hP m hm)

/-! ### Controls -/

/-- The logarithmic mean of `invSeq` tends to `0`: its logarithmic sum
is `∑ 1/(n+1)^2`, bounded. The nonzero limit in `(P1log)` is
essential, and the real shift is killed by `(P1log)` with limit `0`. -/
theorem invSeq_logMean_tendsto_zero :
    Tendsto (logMean invSeq) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 with hC
  have hbound : ∀ N : ℕ, ‖logSum invSeq N‖ ≤ C := by
    intro N
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => ?_).trans
      (summable_inv_sq_succ.sum_le_tsum _ (fun n _ => by positivity))
    rw [norm_div, Complex.norm_natCast]
    have hnorm : ‖invSeq (n + 1)‖ = 1 / ((n : ℝ) + 1) := by
      have heq : invSeq (n + 1) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        simp [invSeq]
      rw [heq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_div]
    rw [hnorm]
    push_cast
    rw [div_div, ← pow_two]
  refine squeeze_zero' (g := fun N : ℕ => C / Real.log N) ?_ ?_
    (tendsto_const_div_log C)
  · filter_upwards with N
    exact norm_nonneg _
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hnorm : ‖logMean invSeq N‖ = ‖logSum invSeq N‖ / Real.log N := by
      rw [logMean, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlog]
    rw [hnorm]
    exact (div_le_div_iff₀ hlog hlog).mpr
      (mul_le_mul_of_nonneg_right (hbound N) hlog.le)

/-- `invSeq` fails `(P1log)`. -/
theorem invSeq_not_p1log : ¬ P1log invSeq := by
  rintro ⟨L, hL, hlim⟩
  exact hL (tendsto_nhds_unique hlim invSeq_logMean_tendsto_zero)

/-- Harmonic numbers over `log N` tend to `1`, from
`log (N+1) ≤ H_N ≤ 1 + log N`. -/
theorem tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ : ℕ => (1 : ℝ))
    (h := fun N : ℕ => 1 + 1 / Real.log N) ?_ ?_ ?_
  · have h := tendsto_const_div_log 1
    simpa using tendsto_const_nhds.add h
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [le_div_iff₀ hlog, one_mul]
    refine (Real.log_le_log (by positivity) ?_).trans (log_add_one_le_harmonic N)
    exact_mod_cast Nat.le_succ N
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [div_le_iff₀ hlog]
    have h := harmonic_le_one_add_log N
    have heq : (1 + 1 / Real.log N) * Real.log N = Real.log N + 1 := by
      field_simp
    rw [heq]
    linarith

/-- The logarithmic mean of a constant sequence tends to the constant. -/
theorem const_logMean_tendsto (c : ℂ) :
    Tendsto (logMean (fun _ => c)) atTop (𝓝 c) := by
  have hreal : Tendsto (fun N : ℕ => (((harmonic N : ℝ) / Real.log N : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
      tendsto_harmonic_div_log
    exact h.congr (fun N => rfl)
  have h : Tendsto (fun N : ℕ =>
      c * (((harmonic N : ℝ) / Real.log N : ℝ) : ℂ)) atTop (𝓝 c) := by
    simpa using hreal.const_mul c
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : (Real.log N : ℂ) ≠ 0 := by
    have : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact_mod_cast ne_of_gt this
  have hsum : logSum (fun _ => c) N = c * ((harmonic N : ℝ) : ℂ) := by
    rw [logSum, harmonic]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [div_eq_mul_inv]
  rw [logMean, hsum]
  push_cast
  field_simp

/-- Dropping `(M)`: the constant sequence `-1` satisfies `(A0log)` and
`(P1log)` with limit `-1`, and is not completely multiplicative. -/
theorem constNeg_a0log_p1log_not_compMult :
    A0log (fun _ => -1) ∧ P1log (fun _ => -1)
      ∧ ¬ CompMult (fun _ => -1) := by
  refine ⟨?_, ⟨-1, by norm_num, const_logMean_tendsto (-1)⟩,
    constNeg_a0_p1_not_compMult.2.2⟩
  simp [A0log, weightedVar]

/-- **`(A0log)` is not derivable from the four faces alone.** The flip
is completely multiplicative and unimodular, a model of the sewing
algebra, and its weighted variation is at least a quarter of `log N`
along `N = 4K`, so `(A0log)` fails. The exact ratio is `4/3`, and its
logarithmic mean tends to `1/3` (lane note), so `(A0log)` is
load-bearing in the rigidity theorem. -/
theorem flipSeq_not_a0log : ¬ A0log flipSeq := by
  intro hA
  have hsub : Tendsto
      (fun K : ℕ => weightedVar flipSeq (4 * K) / Real.log ((4 * K : ℕ) : ℝ))
      atTop (𝓝 0) :=
    hA.comp (tendsto_atTop_mono
      (fun K => Nat.le_mul_of_pos_left K (by norm_num : 0 < 4)) tendsto_id)
  have hge : ∀ K : ℕ, 1 ≤ K →
      (1 : ℝ) / 4 ≤ weightedVar flipSeq (4 * K) / Real.log ((4 * K : ℕ) : ℝ) := by
    intro K hK
    have hlog : 0 < Real.log ((4 * K : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * K))
    have hw : (harmonic K : ℝ) / 2 ≤ weightedVar flipSeq (4 * K) := by
      have hH : (harmonic K : ℝ)
          = ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) := by
        rw [harmonic]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        rw [one_div]
      have himg : ∑ k ∈ Finset.range K,
            ‖flipSeq (4 * k + 2) - flipSeq (4 * k + 1)‖ / (4 * k + 1 : ℕ)
          ≤ weightedVar flipSeq (4 * K) := by
        rw [weightedVar,
          ← Finset.sum_image (s := Finset.range K) (g := fun k => 4 * k)
            (f := fun n => ‖flipSeq (n + 2) - flipSeq (n + 1)‖ / (n + 1 : ℕ))
            (fun a _ b _ hab => by dsimp only at hab; omega)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_image, Finset.mem_range] at hn ⊢
          obtain ⟨k, hk, rfl⟩ := hn
          omega
        · intro n _ _
          positivity
      refine (le_trans ?_ himg)
      rw [hH, Finset.sum_div]
      apply Finset.sum_le_sum
      intro k _
      rw [flipSeq_four_mul_add_two k,
        flipSeq_of_odd (by omega : ¬ 2 ∣ 4 * k + 1)]
      have hk : (0 : ℝ) ≤ k := by positivity
      rw [show ‖(-1 : ℂ) - 1‖ = 2 by norm_num]
      rw [show (1 / ((k : ℝ) + 1)) / 2 = 1 / (2 * ((k : ℝ) + 1)) by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    rw [le_div_iff₀ hlog]
    have hlogle : Real.log ((4 * K : ℕ) : ℝ)
        ≤ 2 * Real.log ((K : ℝ) + 1) := by
      have h1 : Real.log ((4 * K : ℕ) : ℝ)
          ≤ Real.log (((K : ℝ) + 1) ^ 2) := by
        apply Real.log_le_log (by positivity)
        push_cast
        have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith [sq_nonneg ((K : ℝ) - 1)]
      refine h1.trans_eq ?_
      rw [Real.log_pow]
      push_cast
      ring
    have hHlog : Real.log ((K : ℝ) + 1) ≤ harmonic K := by
      have h := log_add_one_le_harmonic K
      push_cast at h ⊢
      exact h
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hsub
    (eventually_atTop.2 ⟨1, fun K hK => hge K hK⟩)
  norm_num at hlim

/-- **Pricing package.** `(A0log)` is sewing-side given Item 2
(Hilbert–Schmidt implies it with `O(1)` weighted variation, the
dilation line satisfies it) but is not a consequence of the four faces
alone (the flip, completely multiplicative and unimodular, fails it);
`(P1log)` is the anchor in logarithmic form (the dilation line fails
it at every nonzero centre, so on the Item-2 line it fails away
from `τ = 0`); and `(M) + (U) + (A0log) + (P1log)` rigidity holds, with
each hypothesis load-bearing against `mTau`/`invSeq`, `flipSeq`, and
the constant `-1` respectively. -/
theorem logMean_pricing_package {τ : ℝ} (hτ : τ ≠ 0) :
    (∀ α : ℕ → ℂ, HilbertSchmidtShiftComm α → A0log α)
      ∧ A0log (mTau τ) ∧ ¬ P1log (mTau τ)
      ∧ CompMult flipSeq ∧ Unimodular flipSeq ∧ ¬ A0log flipSeq
      ∧ CompMult invSeq ∧ ¬ P1log invSeq
      ∧ (∀ α : ℕ → ℂ, CompMult α → Unimodular α → A0log α → P1log α
          → ∀ m : ℕ, 1 ≤ m → α m = 1) :=
  ⟨fun _ h => a0log_of_hilbertSchmidt h, mTau_a0log τ, mTau_not_p1log hτ,
    flipSeq_compMult, flipSeq_unimodular, flipSeq_not_a0log,
    invSeq_compMult, invSeq_not_p1log,
    fun _ hM hU hA hP => eq_one_of_compMult_unimodular_a0log_p1log hM hU hA hP⟩

#print axioms GppECorrLogMean.a0log_of_hilbertSchmidt
#print axioms GppECorrLogMean.norm_logSum_sub_le
#print axioms GppECorrLogMean.tendsto_logMean_zero_of_ne_one
#print axioms GppECorrLogMean.eq_one_of_compMult_unimodular_a0log_p1log
#print axioms GppECorrLogMean.mTau_not_p1log
#print axioms GppECorrLogMean.invSeq_not_p1log
#print axioms GppECorrLogMean.flipSeq_not_a0log
#print axioms GppECorrLogMean.constNeg_a0log_p1log_not_compMult
#print axioms GppECorrLogMean.logMean_pricing_package

end GppECorrLogMean
