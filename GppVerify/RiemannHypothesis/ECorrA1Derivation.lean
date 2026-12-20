import GppVerify.RiemannHypothesis.ECorrStarBound
import GppVerify.RiemannHypothesis.AdditiveCouplingRigidity

/-!
# Deriving (A1): the exact ideal threshold

`(A1)` is `TraceClassShiftComm α`: the weighted-shift weights
`‖α (n+1) - α n‖` of `[U_α, S]` are summable (`𝔖₁`). In the sewing
lane's reading, the four-face sewing data with flow continuity (Item 2)
land on the dilation line `m_τ n = exp (i τ log n)`. Its weights are
at most `|τ| / (n+1)` (`mTau_weakS1`): Hilbert–Schmidt (`𝔖₂`,
`mTau_hilbertSchmidt`), weak `𝔖₁`, and not in `𝔖₁` for `τ ≠ 0`
(`mTau_not_traceClass`). This module
classifies, at exact scope, which weakenings of `(A1)` still pin
`α ≡ 1` under complete multiplicativity `(M)` and unimodularity `(U)`,
and which do not. The threshold is the harmonic sequence `1 / n`
itself.

Pinning weakenings (under `(M) + (U)` each implies `α ≡ 1`, as
`(A1)` does; the converse is immediate, since `α ≡ 1` has zero
variation, and is not stated as a theorem. `(A1)` implies geometric
Dixmier zero, `geometricDixmierZero_of_traceClass`; the natural-order
`Lorentz12Variation` below is a separate sufficient condition that
the module does not compare with `(A1)`):

* **Block variation.** If for every `m ≥ 1` the variation over some
  geometric block `[m^j, m^(j+1))` is arbitrarily small, then
  `α m = 1` (`eq_one_of_blockVar_small`): telescoping across the block
  bounds `‖α m - 1‖` by the block variation, since
  `α (m^(j+1)) - α (m^j) = (α m - 1) * α (m^j)` and `‖α (m^j)‖ = 1`.
  Only one small block per `m` is needed, not a summable tail.
* **Averaged variation / geometric Dixmier zero.**
  `GeometricDixmierZero α` asks that the cumulative variation up to
  `m^J` be `≤ ε * J` for some `J ≥ 1`, for every `m ≥ 2` and
  `ε > 0` — the Dixmier mean `(1 / log N) * ∑_{n ≤ N} ‖α (n+1) - α n‖`
  having `liminf` zero along geometric scales. It pins
  (`eq_one_of_geometricDixmierZero`): some block in the partition of
  `[1, m^J)` has variation at most the average. `(A1)` implies it
  (`geometricDixmierZero_of_traceClass`), since cumulative variation
  is then bounded while `ε * J` is not.
* **Lorentz-type `L^{1,2}` variation.** `Lorentz12Variation α` is
  `∑ k * ‖α (k+1) - α k‖ ^ 2 < ∞` (the Lorentz `L^{1,2}` condition in
  natural order; for the dilation line the weights decrease, so this
  is the rearranged condition there). It pins
  (`eq_one_of_lorentz12`): Cauchy–Schwarz on a geometric block bounds
  the squared block variation by the block's weighted sum times
  `∑ 1 / k ≤ m`, and the weighted block sums tend to `0`.

Non-pinning weakenings (conditions the dilation line `m_τ`, `τ ≠ 0`,
satisfies):

* **Weak `𝔖₁`** (`WeakS1Variation`, weights `O (1 / n)`):
  `mTau_weakS1`, with constant `|τ|`.
* **Weighted `𝔖₁` with weight `1 / n`** (`WeightedInvVariation`):
  `mTau_weightedInv`. The threshold weight is `1 / log n`; any weight
  with `∑ w_n / n < ∞` admits `m_τ`.
* Hilbert–Schmidt `𝔖₂` (`mTau_hilbertSchmidt`, in the additive
  coupling module).

And `m_τ` fails every pinning weakening above
(`mTau_not_geometricDixmierZero`, `mTau_not_lorentz12`), by the pinning
theorems and `mTau_compMult_unimodular_not_one`. The asymptotic
reading (block variation over `[2^j, 2^(j+1))` near `|τ| * log 2`,
cumulative variation near `|τ| * log N`, Dixmier trace `|τ|`, Lorentz
`L^{1,2}` partial sums near `τ² * log N`) belongs to the sewing lane's
note; the module proves the failures and the weak-`𝔖₁` upper bound.
In that reading the sewing output sits on the weak-`𝔖₁` side of the
threshold, and every condition on the pinning side is a
twist-breaking anchor equivalent to `τ = 0` on the Item-2 line.

Relative-trace / Krein readings do not cross the threshold either:
the conjugated shift `U_α⁻¹ S U_α` is a weighted shift with weights
`α (n+1) / α n`, and `‖α (n+1) / α n - 1‖ = ‖α (n+1) - α n‖`
(`norm_div_sub_one_of_unimodular`): conjugation is unitarily trivial
(the reading is that relative trace and spectral shift of the pair
vanish), while the difference from `S` has exactly the `(A1)` weights,
weak-`𝔖₁` and not `𝔖₁` for `m_τ`. The module proves the weight
identity; the relative-trace reading is the sewing lane's.

Controls: the flip and the real shift satisfy the paired determinant
clauses and die by continuity and unitarity (`detRay_flipChar`,
`detRay_alphaTheta`, `alphaTheta_not_unimodular`); in the framework's
reading Davenport–Heilbronn has no multiplicative datum. None of the
ideal conditions here is their gate; in the sewing lane's reading the
gate for `m_τ` is the harmonic threshold.

Exact scope. Sequence-level Schatten/Lorentz/Dixmier conditions read
through the weighted shift `[U_α, S]`, as in
`AdditiveCouplingRigidity`; no operator, sewing fibre, or spectral
shift function is constructed. The classification prices what a
sewing derivation of `(A1)` would have to produce: averaged variation
`o (log N)`, a Lorentz `L^{1,q}` bound with `q < ∞`, or Dixmier trace
zero — each false on the sewing model `m_τ`, `τ ≠ 0`. `s = Δ`
regardless; this is the mechanism layer.

Unconditional. No `sorry`, no axioms beyond the standard three, no
named premises.
-/

namespace GppECorrA1Derivation

open Finset Filter Topology
open GppAdditiveCoupling

/-! ### Cumulative and block variation -/

/-- Cumulative variation `∑_{1 ≤ k < N} ‖α (k+1) - α k‖`: the trace
norm of the finite section of `[U_α, S]` below `N`. -/
noncomputable def cumVar (α : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 N, ‖α (k + 1) - α k‖

/-- Variation over the geometric block `[m^j, m^(j+1))`. -/
noncomputable def blockVar (α : ℕ → ℂ) (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), ‖α (k + 1) - α k‖

theorem cumVar_nonneg (α : ℕ → ℂ) (N : ℕ) : 0 ≤ cumVar α N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem blockVar_nonneg (α : ℕ → ℂ) (m j : ℕ) : 0 ≤ blockVar α m j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Cumulative variation up to `m^J` is the sum of the first `J`
geometric block variations. -/
theorem cumVar_pow_eq_sum_blockVar (α : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    cumVar α (m ^ J) = ∑ j ∈ Finset.range J, blockVar α m j := by
  induction J with
  | zero => simp [cumVar]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold cumVar blockVar
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_pow J m hm)
      (Nat.pow_le_pow_right hm (Nat.le_succ J))]

/-- Telescoping: `‖α b - α a‖` is at most the variation over
`[a, b)`. -/
theorem norm_sub_le_sum_Ico (α : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ‖α b - α a‖ ≤ ∑ k ∈ Finset.Ico a b, ‖α (k + 1) - α k‖ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have h : α (b + 1) - α a = (α (b + 1) - α b) + (α b - α a) := by ring
    calc ‖α (b + 1) - α a‖ ≤ ‖α (b + 1) - α b‖ + ‖α b - α a‖ := by
          rw [h]; exact norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.Ico a b, ‖α (k + 1) - α k‖) + ‖α (b + 1) - α b‖ := by
          linarith [ih]

/-- **The block bound.** Under `(M)` and `(U)`, `‖α m - 1‖` is at
most the variation over every geometric block `[m^j, m^(j+1))`:
`α (m^(j+1)) - α (m^j) = (α m - 1) * α (m^j)`, the second factor has
norm `1`, and telescoping bounds the left side by the block
variation. One small block therefore pins `α m`. -/
theorem norm_alpha_sub_one_le_blockVar {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ‖α m - 1‖ ≤ blockVar α m j := by
  have hmj : 1 ≤ m ^ j := Nat.one_le_pow j m hm
  have hmul : α (m ^ (j + 1)) = α m * α (m ^ j) := by
    rw [pow_succ']
    exact hM.2 m (m ^ j) hm hmj
  have hdiff : α (m ^ (j + 1)) - α (m ^ j) = (α m - 1) * α (m ^ j) := by
    rw [hmul]; ring
  have hnorm : ‖α (m ^ (j + 1)) - α (m ^ j)‖ = ‖α m - 1‖ := by
    rw [hdiff, norm_mul, hU _ hmj, mul_one]
  rw [← hnorm]
  exact norm_sub_le_sum_Ico α (Nat.pow_le_pow_right hm (Nat.le_succ j))

/-- **Block pinning.** If every `m ≥ 1` has arbitrarily small
geometric block variation, then `α ≡ 1` under `(M)` and `(U)`. This
is implied by `(A1)` (every tail block of a summable sequence is
small), and one small block per `m` suffices; the averaged condition
below produces exactly that. -/
theorem eq_one_of_blockVar_small {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α)
    (hsmall : ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
      ∃ j : ℕ, blockVar α m j < ε) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  intro m hm
  by_contra hne
  have hpos : 0 < ‖α m - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact hne
  obtain ⟨j, hj⟩ := hsmall m hm _ hpos
  exact absurd (norm_alpha_sub_one_le_blockVar hM hU hm j) (not_le_of_gt hj)

/-! ### Averaged variation: geometric Dixmier zero -/

/-- **Geometric Dixmier zero.** The cumulative variation up to `m^J`
is at most `ε * J` for some `J ≥ 1`, for every `m ≥ 2` and `ε > 0`:
the Dixmier mean `(1 / log N) * cumVar α N` has `liminf` zero along
geometric scales `N = m^J` (where `log N = J * log m`). For the
dilation line the sewing lane's reading is that the Dixmier mean is
`|τ|`; the module proves that geometric Dixmier zero fails for every
`τ ≠ 0` (`mTau_not_geometricDixmierZero`). -/
def GeometricDixmierZero (α : ℕ → ℂ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ J : ℕ, 1 ≤ J ∧ cumVar α (m ^ J) ≤ ε * J

/-- **Averaged variation pins.** Geometric Dixmier zero implies
`α ≡ 1` under `(M)` and `(U)`: the block partition of `[1, m^J)`
has a block of variation at most the average `ε`, and the block
bound finishes. Averaged variation `o (log N)` is implied by `(A1)`
(`geometricDixmierZero_of_traceClass`) and already separates the
dilation line. -/
theorem eq_one_of_geometricDixmierZero {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α) (hD : GeometricDixmierZero α) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  apply eq_one_of_blockVar_small hM hU
  intro m hm ε hε
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, by simp [blockVar, hε]⟩
  · obtain ⟨J, hJ, hcum⟩ := hD m hm2 (ε / 2) (by linarith)
    rw [cumVar_pow_eq_sum_blockVar α (by omega) J] at hcum
    have hsum : ∑ j ∈ Finset.range J, blockVar α m j ≤
        ∑ _j ∈ Finset.range J, ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      exact hcum
    obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le
      (Finset.nonempty_range_iff.mpr (by omega : J ≠ 0)) hsum
    exact ⟨j, lt_of_le_of_lt hj (by linarith)⟩

/-- `(A1)` implies geometric Dixmier zero: cumulative variation is
bounded by the total variation while `ε * J` grows. The averaged
condition is the weaker hypothesis; `eq_one_of_geometricDixmierZero`
therefore strengthens the rigidity theorem's hypothesis side. -/
theorem geometricDixmierZero_of_traceClass {α : ℕ → ℂ}
    (hA : TraceClassShiftComm α) : GeometricDixmierZero α := by
  intro m hm ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖) 0 / ε)
  refine ⟨J + 1, by omega, ?_⟩
  have hbound : cumVar α (m ^ (J + 1)) ≤
      ∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ := by
    unfold cumVar
    rw [Finset.sum_Ico_eq_sum_range]
    have heq : (∑ k ∈ Finset.range (m ^ (J + 1) - 1),
        ‖α (1 + k + 1) - α (1 + k)‖) =
        ∑ k ∈ Finset.range (m ^ (J + 1) - 1), ‖α (k + 2) - α (k + 1)‖ := by
      apply Finset.sum_congr rfl
      intro k _
      have h1 : 1 + k + 1 = k + 2 := by omega
      have h2 : 1 + k = k + 1 := by omega
      rw [h1, h2]
    rw [heq]
    apply Summable.sum_le_tsum
    · intro i _
      apply norm_nonneg
    · exact hA
  have hJ' : (max (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖) 0) < ε * (J + 1) := by
    have h1 : max (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖) 0 / ε < J + 1 := by
      have : (J : ℝ) < J + 1 := by simp
      linarith [hJ]
    rw [div_lt_iff₀ hε] at h1
    linarith [h1]
  calc cumVar α (m ^ (J + 1)) ≤ ∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖ := hbound
    _ ≤ max (∑' n : ℕ, ‖α (n + 2) - α (n + 1)‖) 0 := le_max_left _ _
    _ ≤ ε * (J + 1) := le_of_lt hJ'
    _ = ε * ((J + 1 : ℕ) : ℝ) := by push_cast; ring

/-! ### Lorentz `L^{1,2}` variation -/

/-- **Lorentz-type `L^{1,2}` variation** in natural order:
`∑ k * ‖α (k+1) - α k‖ ^ 2 < ∞`. For a decreasing weight sequence
this is the Lorentz `L^{1,2}` condition `∑ k * (d*_k) ^ 2 < ∞` on
the rearrangement (the dilation line's weights are bounded by the
decreasing sequence `|τ| / (n+1)`); the module proves that the
condition fails for `τ ≠ 0` (`mTau_not_lorentz12`). -/
def Lorentz12Variation (α : ℕ → ℂ) : Prop :=
  Summable (fun k : ℕ => (k : ℝ) * ‖α (k + 1) - α k‖ ^ 2)

/-- **Lorentz `L^{1,2}` pins.** Under `(M)` and `(U)`,
`Lorentz12Variation α` implies `α ≡ 1`. On a geometric block,
Cauchy–Schwarz gives
`(blockVar) ^ 2 ≤ (∑ k * ‖Δα k‖ ^ 2) * (∑ 1 / k)`, the harmonic
block sum is at most `m`, and the weighted block sums are
differences of partial sums of a convergent series, hence
arbitrarily small far out. The same argument with Hölder gives
the Lorentz `L^{1,q}` conditions for `q < ∞` (a reading of the sewing
lane, stated here only for `q = 2`); `q = ∞` is weak `𝔖₁`, which does
not pin (`mTau_weakS1`). -/
theorem eq_one_of_lorentz12 {α : ℕ → ℂ} (hM : CompMult α)
    (hU : Unimodular α) (hL : Lorentz12Variation α) :
    ∀ m : ℕ, 1 ≤ m → α m = 1 := by
  apply eq_one_of_blockVar_small hM hU
  intro m hm ε hε
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, by simp [blockVar, hε]⟩
  -- weighted block sums tend to zero
  set b : ℕ → ℝ := fun k => (k : ℝ) * ‖α (k + 1) - α k‖ ^ 2 with hb
  have hbnn : ∀ k, 0 ≤ b k := fun k => by positivity
  have hS : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, b k) atTop
      (𝓝 (∑' k : ℕ, b k)) := hL.hasSum.tendsto_sum_nat
  have hpow : Tendsto (fun j : ℕ => m ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < m)
  have hblock_tendsto : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), b k)
      atTop (𝓝 0) := by
    have heq : ∀ j : ℕ, (∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), b k) =
        (∑ k ∈ Finset.range (m ^ (j + 1)), b k) -
          ∑ k ∈ Finset.range (m ^ j), b k := by
      intro j
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))]
      ring
    simp only [heq]
    have h1 := hS.comp (hpow.comp (tendsto_add_atTop_nat 1))
    have h2 := hS.comp hpow
    have := h1.sub h2
    simpa using this
  obtain ⟨j, hj⟩ := (hblock_tendsto.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / m by positivity))).exists
  refine ⟨j, ?_⟩
  -- Cauchy–Schwarz on the block
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (m ^ j) (m ^ (j + 1)))
    (fun k => Real.sqrt k * ‖α (k + 1) - α k‖)
    (fun k => (Real.sqrt k)⁻¹)
  have hprod : ∀ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)),
      Real.sqrt k * ‖α (k + 1) - α k‖ * (Real.sqrt k)⁻¹ =
        ‖α (k + 1) - α k‖ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkpos : (0 : ℝ) < k := by
      have : 1 ≤ m ^ j := Nat.one_le_pow j m (by omega)
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < m ^ j) hk.1
    field_simp
  rw [Finset.sum_congr rfl hprod] at hcs
  have hf2 : ∀ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)),
      (Real.sqrt k * ‖α (k + 1) - α k‖) ^ 2 = b k := by
    intro k _
    simp only [hb]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k)]
  rw [Finset.sum_congr rfl hf2] at hcs
  have hg2 : ∀ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)),
      ((Real.sqrt k)⁻¹) ^ 2 = 1 / k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkpos : (0 : ℝ) < k := by
      exact_mod_cast lt_of_lt_of_le (pow_pos (by omega : 0 < m) j) hk.1
    rw [inv_pow, Real.sq_sqrt hkpos.le, one_div]
  rw [Finset.sum_congr rfl hg2] at hcs
  have hharm : ∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), (1 : ℝ) / k ≤ m := by
    have hcard : (Finset.Ico (m ^ j) (m ^ (j + 1))).card ≤ m * m ^ j := by
      rw [Nat.card_Ico, pow_succ]
      have : m ^ j * m - m ^ j ≤ m ^ j * m := Nat.sub_le _ _
      calc m ^ j * m - m ^ j ≤ m ^ j * m := this
        _ = m * m ^ j := by ring
    calc ∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), (1 : ℝ) / k
        ≤ (Finset.Ico (m ^ j) (m ^ (j + 1))).card • (1 / (m ^ j : ℝ)) := by
          apply Finset.sum_le_card_nsmul
          intro k hk
          rw [Finset.mem_Ico] at hk
          apply one_div_le_one_div_of_le
          · exact_mod_cast pow_pos (by omega : 0 < m) j
          · exact_mod_cast hk.1
      _ ≤ (m * m ^ j : ℕ) • (1 / (m ^ j : ℝ)) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (by positivity)
      _ = m := by
          rw [nsmul_eq_mul]
          push_cast
          field_simp [pow_ne_zero j (show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))]
  have hblock_nn : 0 ≤ blockVar α m j := blockVar_nonneg α m j
  have hsq : (blockVar α m j) ^ 2 < ε ^ 2 := by
    unfold blockVar
    calc (∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), ‖α (k + 1) - α k‖) ^ 2
        ≤ (∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), b k) *
            ∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), (1 : ℝ) / k := hcs
      _ ≤ (∑ k ∈ Finset.Ico (m ^ j) (m ^ (j + 1)), b k) * m :=
          mul_le_mul_of_nonneg_left hharm
            (Finset.sum_nonneg fun k _ => hbnn k)
      _ < (ε ^ 2 / m) * m :=
          mul_lt_mul_of_pos_right hj (by positivity)
      _ = ε ^ 2 := by
          field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)]
  have := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg hblock_nn, abs_of_pos hε] at this

/-! ### Weak `𝔖₁` and weighted `𝔖₁`: the countermodel side -/

/-- **Weak `𝔖₁` variation**: weights `O (1 / n)`. This is the
Lorentz `L^{1,∞}` borderline; the dilation line sits exactly on it. -/
def WeakS1Variation (α : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * ‖α (n + 2) - α (n + 1)‖ ≤ C

/-- The dilation line has weak-`𝔖₁` variation with constant `|τ|`:
`‖m_τ (n+2) - m_τ (n+1)‖ ≤ |τ| / (n+1)`. Weak `𝔖₁` therefore does
not pin, at any constant. -/
theorem mTau_weakS1 (τ : ℝ) : WeakS1Variation (mTau τ) := by
  refine ⟨|τ|, fun n => ?_⟩
  have h := norm_mTau_diff_le τ n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1) * ‖mTau τ (n + 2) - mTau τ (n + 1)‖
      ≤ ((n : ℝ) + 1) * (|τ| / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = |τ| := by field_simp

/-- **Weighted `𝔖₁` with weight `1 / n`.** -/
def WeightedInvVariation (α : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => ‖α (n + 2) - α (n + 1)‖ / ((n : ℝ) + 1))

/-- The dilation line has summable `1 / n`-weighted variation:
terms are at most `|τ| / (n+1) ^ 2`. Weighted trace class with a
weight `w` admits `m_τ` whenever `∑ w_n / n < ∞`; the threshold
weight is `1 / log n` (the sewing lane's reading: its weighted sum
for `m_τ` diverges like `|τ| * log log N`). -/
theorem mTau_weightedInv (τ : ℝ) : WeightedInvVariation (mTau τ) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_inv_sq_succ.mul_left |τ|)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ‖mTau τ (n + 2) - mTau τ (n + 1)‖ / ((n : ℝ) + 1)
      ≤ (|τ| / ((n : ℝ) + 1)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (norm_mTau_diff_le τ n) hn.le
    _ = |τ| * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- The dilation line at `τ ≠ 0` fails geometric Dixmier zero, by
`eq_one_of_geometricDixmierZero` and `mTau` not being identically
`1`; the sewing lane's reading is that its Dixmier mean is `|τ|`. -/
theorem mTau_not_geometricDixmierZero {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ GeometricDixmierZero (mTau τ) := by
  intro hD
  obtain ⟨hM, hU, m, hm, hne⟩ := mTau_compMult_unimodular_not_one hτ
  exact hne (eq_one_of_geometricDixmierZero hM hU hD m hm)

/-- The dilation line at `τ ≠ 0` fails Lorentz `L^{1,2}` variation, by
`eq_one_of_lorentz12` and `mTau` not being identically `1`; the
sewing lane's reading is that its partial sums grow like
`τ² * log N`. -/
theorem mTau_not_lorentz12 {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ Lorentz12Variation (mTau τ) := by
  intro hL
  obtain ⟨hM, hU, m, hm, hne⟩ := mTau_compMult_unimodular_not_one hτ
  exact hne (eq_one_of_lorentz12 hM hU hL m hm)

/-! ### Relative trace / Krein blindness -/

/-- **Conjugation weights are the commutator weights.** For
unimodular `α`, the conjugated shift `U_α⁻¹ S U_α` has weights
`α (n+1) / α n`, and `‖α (n+1) / α n - 1‖ = ‖α (n+1) - α n‖`: the
difference `U_α⁻¹ S U_α - S` has exactly the `(A1)` weights. The
sewing lane's reading is that the pair `(S, U_α⁻¹ S U_α)` is
unitarily equivalent, so relative-trace / spectral-shift invariants of
the pair vanish and Krein-type data see the conjugation rather than
the commutator; for `m_τ` the difference is weak-`𝔖₁` and not `𝔖₁`
by the lemmas above. This theorem is the weight identity. -/
theorem norm_div_sub_one_of_unimodular {α : ℕ → ℂ} (hU : Unimodular α)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖α (n + 1) / α n - 1‖ = ‖α (n + 1) - α n‖ := by
  have hαn : α n ≠ 0 := by
    intro h
    have := hU n hn
    rw [h] at this
    simp at this
  have h : α (n + 1) / α n - 1 = (α (n + 1) - α n) / α n := by
    field_simp
  rw [h, norm_div, hU n hn, div_one]

/-! ### The threshold package -/

/-- **Threshold package.** At every centre `τ ≠ 0` the dilation line
— the sewing model under `(M)`, `(U)` and flow continuity — has
weak-`𝔖₁` variation, Hilbert–Schmidt variation, and summable
`1 / n`-weighted variation, and fails `(A1)`, geometric Dixmier
zero, and Lorentz `L^{1,2}` variation. The pinning side of the
threshold (`eq_one_of_geometricDixmierZero`, `eq_one_of_lorentz12`,
`eq_one_of_blockVar_small`) is therefore exactly the side sewing
does not reach: a derivation of `(A1)` from sewing would have to
produce averaged variation `o (log N)` or a Lorentz `L^{1,q}`,
`q < ∞`, bound, each false on this model. Controls: the flip and
the real shift satisfy the paired determinant clauses
(`detRay_flipChar`, `detRay_alphaTheta`) and the real shift is not
unimodular (`alphaTheta_not_unimodular`); their gates are continuity
and unitarity, not any ideal condition here. -/
theorem a1_threshold_package {τ : ℝ} (hτ : τ ≠ 0) :
    CompMult (mTau τ) ∧ Unimodular (mTau τ) ∧
    WeakS1Variation (mTau τ) ∧ HilbertSchmidtShiftComm (mTau τ) ∧
    WeightedInvVariation (mTau τ) ∧
    ¬ TraceClassShiftComm (mTau τ) ∧
    ¬ GeometricDixmierZero (mTau τ) ∧
    ¬ Lorentz12Variation (mTau τ) ∧
    GppECorrRealFormLine.DetRay GppSewingAdjunctionIndependence.flipChar ∧
    (∀ θ : ℝ, GppECorrRealFormLine.DetRay
      (GppECorrKleinReality.alphaTheta θ)) ∧
    (∀ θ : ℝ, θ ≠ 0 →
      ¬ Unimodular (GppECorrKleinReality.alphaTheta θ)) :=
  ⟨(mTau_compMult_unimodular_not_one hτ).1,
    (mTau_compMult_unimodular_not_one hτ).2.1,
    mTau_weakS1 τ, mTau_hilbertSchmidt τ, mTau_weightedInv τ,
    mTau_not_traceClass hτ, mTau_not_geometricDixmierZero hτ,
    mTau_not_lorentz12 hτ,
    GppECorrDeterminantSection.detRay_flipChar,
    GppECorrDeterminantSection.detRay_alphaTheta,
    fun _θ hθ => GppECorrKleinReality.alphaTheta_not_unimodular hθ⟩

end GppECorrA1Derivation

#print axioms GppECorrA1Derivation.norm_alpha_sub_one_le_blockVar
#print axioms GppECorrA1Derivation.eq_one_of_blockVar_small
#print axioms GppECorrA1Derivation.eq_one_of_geometricDixmierZero
#print axioms GppECorrA1Derivation.geometricDixmierZero_of_traceClass
#print axioms GppECorrA1Derivation.eq_one_of_lorentz12
#print axioms GppECorrA1Derivation.mTau_weakS1
#print axioms GppECorrA1Derivation.mTau_weightedInv
#print axioms GppECorrA1Derivation.mTau_not_geometricDixmierZero
#print axioms GppECorrA1Derivation.mTau_not_lorentz12
#print axioms GppECorrA1Derivation.norm_div_sub_one_of_unimodular
#print axioms GppECorrA1Derivation.a1_threshold_package
