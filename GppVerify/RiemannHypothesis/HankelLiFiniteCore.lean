import Mathlib.Tactic

/-!
# Hankel moments and the Li coefficients: finite core (Google80 next kill)

Two finite mechanisms, proved exactly, that the infinite statements rest on.

**Hankel / Stieltjes positivity.**  For a finitely supported nonnegative
weight `w` at points `x`, the moment sequence `mₖ = ∑ᵢ wᵢ xᵢᵏ` has
positive semidefinite Hankel forms at every order, and if moreover
`xᵢ ≥ 0` the *shifted* Hankel form (moments `m_{i+j+1}`) is also PSD:
the sequence is a Stieltjes moment sequence.  Both are stated as quadratic
forms, which is the form in which they are used.

**Li coefficients, finite truncation.**  For a finite set `S` of putative
zeros `ρ ≠ 0`, the truncated Li coefficient is
`λₙ(S) = ∑_{ρ ∈ S} (1 - (1 - 1/ρ)ⁿ)`.  Proved:

* `λ₀ = 0`, `λ₁ = ∑ 1/ρ`, and the exact difference recursion
  `λ_{n+1} - λₙ = ∑ (1 - 1/ρ)ⁿ / ρ`;
* if every `ρ ∈ S` lies on the critical line (`Re ρ = 1/2`), then
  `|1 - 1/ρ| = 1` and `Re λₙ(S) ≥ 0` for every `n` — the finite shadow of
  Li's criterion, with no analysis;
* the shadow pair `ρ, 1 - ρ` contributes `2 - wⁿ - w⁻ⁿ` with
  `w = 1 - 1/ρ`; for real `w > 0`, `w ≠ 1`, this is **strictly negative**
  for every `n ≥ 1` — an off-line real pair is detected at every order,
  which is the finite falsifier direction.

Scope, exactly: finite sets, finite orders.  The passage `S ↑` all zeros
(convergence of `λₙ`, Li's criterion itself) is outside the stated scope.
-/

namespace GppGoogle80.HankelLi

open scoped BigOperators

/-! ## Hankel and shifted-Hankel (Stieltjes) positivity -/

/-- The `k`-th moment of a finitely supported weight. -/
noncomputable def moment {ι : Type*} [Fintype ι] (w x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i : ι, w i * (x i) ^ k

/-- **Hankel PSD at every order**: the quadratic form of the Hankel matrix
`(m_{i+j})` is a sum of squares against the weight. -/
theorem hankel_form_nonneg {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      c i * c j * moment w x ((i : ℕ) + (j : ℕ)) := by
  have h : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * moment w x ((i : ℕ) + (j : ℕ)))
      = ∑ t : ι, w t * (∑ i : Fin (N + 1), c i * (x t) ^ (i : ℕ)) ^ 2 := by
    have hterm : ∀ i j : Fin (N + 1),
        c i * c j * moment w x ((i : ℕ) + (j : ℕ))
          = ∑ t : ι, w t * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) := by
      intro i j
      unfold moment
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add]
      ring
    simp_rw [hterm]
    calc (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ t : ι,
            w t * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)))
        = ∑ i : Fin (N + 1), ∑ t : ι, ∑ j : Fin (N + 1),
            w t * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : ι, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            w t * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) :=
          Finset.sum_comm
      _ = ∑ t : ι, w t * (∑ i : Fin (N + 1), c i * (x t) ^ (i : ℕ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [h]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _)

/-- **Shifted Hankel / Stieltjes PSD**: with support in `[0, ∞)` the shifted
form `(m_{i+j+1})` is also PSD.  Hankel + shifted Hankel is exactly the
finite Stieltjes moment condition. -/
theorem shifted_hankel_form_nonneg {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      c i * c j * moment w x ((i : ℕ) + (j : ℕ) + 1) := by
  have h : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * moment w x ((i : ℕ) + (j : ℕ) + 1))
      = ∑ t : ι, (w t * x t) * (∑ i : Fin (N + 1), c i * (x t) ^ (i : ℕ)) ^ 2 := by
    have hterm : ∀ i j : Fin (N + 1),
        c i * c j * moment w x ((i : ℕ) + (j : ℕ) + 1)
          = ∑ t : ι, (w t * x t) * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) := by
      intro i j
      unfold moment
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add, pow_add]
      ring
    simp_rw [hterm]
    calc (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ t : ι,
            (w t * x t) * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)))
        = ∑ i : Fin (N + 1), ∑ t : ι, ∑ j : Fin (N + 1),
            (w t * x t) * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : ι, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (w t * x t) * (c i * (x t) ^ (i : ℕ)) * (c j * (x t) ^ (j : ℕ)) :=
          Finset.sum_comm
      _ = ∑ t : ι, (w t * x t) * (∑ i : Fin (N + 1), c i * (x t) ^ (i : ℕ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [h]
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (hw t) (hx t)) (sq_nonneg _)

/-- Strictness at order one from two distinct support points is the
determinant identity `m₀m₂ - m₁² = w₁w₂(x₁ - x₂)²`; stated for a general
finite support as: `m₀m₂ - m₁² = ∑_{s<t} wₛw_t(xₛ - x_t)²` is replaced here
by the two-point exact factorisation, the usable finite certificate. -/
theorem two_point_hankel_det (w₁ w₂ x₁ x₂ : ℝ) :
    (w₁ + w₂) * (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2) - (w₁ * x₁ + w₂ * x₂) ^ 2
      = w₁ * w₂ * (x₁ - x₂) ^ 2 := by ring

/-! ## Truncated Li coefficients -/

/-- The Li variable `w = 1 - 1/ρ`.  The critical line `Re ρ = 1/2` is
exactly `|w| = 1` (for `ρ ≠ 0`); see `norm_liVar_eq_one_of_re_eq_half`. -/
noncomputable def liVar (ρ : ℂ) : ℂ := 1 - 1 / ρ

/-- Truncated Li coefficient over a finite set of putative zeros. -/
noncomputable def liCoeff (S : Finset ℂ) (n : ℕ) : ℂ :=
  ∑ ρ ∈ S, (1 - (liVar ρ) ^ n)

theorem liCoeff_zero (S : Finset ℂ) : liCoeff S 0 = 0 := by
  simp [liCoeff]

theorem liCoeff_one (S : Finset ℂ) :
    liCoeff S 1 = ∑ ρ ∈ S, 1 / ρ := by
  unfold liCoeff liVar
  apply Finset.sum_congr rfl
  intro ρ _
  ring

/-- Exact difference recursion: `λ_{n+1} - λₙ = ∑ wⁿ/ρ`.  The increments are
moments of the Li variables against the weights `1/ρ` — the Hankel/Li
bridge at finite level. -/
theorem liCoeff_succ_sub (S : Finset ℂ) (n : ℕ) :
    liCoeff S (n + 1) - liCoeff S n
      = ∑ ρ ∈ S, (liVar ρ) ^ n / ρ := by
  unfold liCoeff liVar
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [pow_succ]
  ring

/-- On the critical line the Li variable is unimodular.  Pure algebra:
`|ρ - 1| = |ρ|` iff `Re ρ = 1/2`. -/
theorem norm_liVar_eq_one_of_re_eq_half {ρ : ℂ} (hρ : ρ ≠ 0)
    (hre : ρ.re = 1 / 2) : ‖liVar ρ‖ = 1 := by
  unfold liVar
  have h : (1 : ℂ) - 1 / ρ = (ρ - 1) / ρ := by field_simp
  rw [h, norm_div]
  rw [div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.mpr hρ)]
  have h1 : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq, hre]
    ring
  have h2 : (0:ℝ) ≤ ‖ρ - 1‖ := norm_nonneg _
  have h3 : (0:ℝ) ≤ ‖ρ‖ := norm_nonneg _
  exact (sq_eq_sq₀ h2 h3).mp h1

/-- A unimodular power has real part at most `1`, so each on-line zero
contributes a nonnegative real part to every Li coefficient. -/
theorem re_one_sub_pow_nonneg_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    0 ≤ (1 - w ^ n).re := by
  have h : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hre : (w ^ n).re ≤ ‖w ^ n‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- **Finite Li positivity on the line**: if every putative zero in `S`
lies on `Re ρ = 1/2`, then `Re λₙ(S) ≥ 0` for all `n`. -/
theorem re_liCoeff_nonneg_of_on_line (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ≠ 0 ∧ ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ (liCoeff S n).re := by
  unfold liCoeff
  rw [show (∑ ρ ∈ S, (1 - (liVar ρ) ^ n)).re
      = ∑ ρ ∈ S, (1 - (liVar ρ) ^ n).re from
    map_sum Complex.reAddGroupHom _ S]
  exact Finset.sum_nonneg fun ρ hρ =>
    re_one_sub_pow_nonneg_of_norm_eq_one
      (norm_liVar_eq_one_of_re_eq_half (hS ρ hρ).1 (hS ρ hρ).2) n

/-- The shadow pair: `liVar (1 - ρ) = (liVar ρ)⁻¹` away from `ρ ∈ {0, 1}`.
The pair `ρ, 1 - ρ` is the quartet's shadow half, and its Li variables are
reciprocal — on the line reciprocal is conjugate, off the line it is not. -/
theorem liVar_one_sub {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    liVar (1 - ρ) = (liVar ρ)⁻¹ := by
  unfold liVar
  have h1' : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

/-- Pair contribution in closed form: `2 - wⁿ - w⁻ⁿ`. -/
theorem li_pair_eq {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) (n : ℕ) :
    (1 - (liVar ρ) ^ n) + (1 - (liVar (1 - ρ)) ^ n)
      = 2 - (liVar ρ) ^ n - ((liVar ρ) ^ n)⁻¹ := by
  rw [liVar_one_sub h0 h1, ← inv_pow]
  ring

/-- **Off-line falsifier, real case**: for real `w > 0`, `w ≠ 1`, the shadow
pair contribution `2 - wⁿ - w⁻ⁿ` is strictly negative at every order
`n ≥ 1`.  So a real off-line pair (equivalently `ρ` real, `ρ ∉ {0, 1/2, 1}`)
violates Li positivity at every finite order — no limit is needed to
detect it. -/
theorem shadow_pair_neg_of_real_ne_one {w : ℝ} (hw : 0 < w) (hw1 : w ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) : 2 - w ^ n - (w ^ n)⁻¹ < 0 := by
  have hwn : w ^ n ≠ 1 := by
    intro h
    rcases lt_or_gt_of_ne hw1 with hlt | hgt
    · have := pow_lt_one₀ hw.le hlt (by omega : n ≠ 0)
      rw [h] at this
      exact lt_irrefl 1 this
    · have := one_lt_pow₀ hgt (by omega : n ≠ 0)
      rw [h] at this
      exact lt_irrefl 1 this
  have hpos : 0 < w ^ n := pow_pos hw n
  have key : 2 < w ^ n + (w ^ n)⁻¹ := by
    have hsq : 0 < (w ^ n - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hwn)
    have hdiv := div_pos hsq hpos
    have hexp : (w ^ n - 1) ^ 2 / w ^ n
        = w ^ n + (w ^ n)⁻¹ - 2 := by field_simp; ring
    rw [hexp] at hdiv
    linarith [hdiv]
  linarith

end GppGoogle80.HankelLi
