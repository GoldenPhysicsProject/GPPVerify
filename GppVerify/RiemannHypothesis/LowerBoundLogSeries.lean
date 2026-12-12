import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Prime.Basic

/-!
# Piece 7: Lemma D1 (log-series bound for the prime outer factor)

Heart's lower-bound blueprint, Piece 7.  For `y ≥ 2`, primes `p ≤ y`,
`z_p(t) = (p : ℂ) ^ (-(1/2 + t * I))` (so `‖z_p t‖ = (p : ℝ) ^ (-1/2 : ℝ)`),
`h(t) = ∏ p, (1 - z_p t)` and `X(t) = Σ p, (z_p t).re`:

* 7a (unconditional): `|Real.log ‖h t‖ + X t| ≤ R / 2 + 3`, where
  `R = Σ p, 1 / p`.
* 7b (conditional): under the explicit Mertens-type hypothesis
  `∃ M₀, ∀ y ≥ 3, R y ≤ Real.log (Real.log y) + M₀` (a hypothesis, never an
  axiom), with `C = Real.exp (3 + M₀ / 2)`,
  `C⁻¹ * (Real.log y) ^ (-1/2 : ℝ) * Real.exp (-X t) ≤ ‖h t‖` and
  `‖h t‖ ≤ C * (Real.log y) ^ (1/2 : ℝ) * Real.exp (-X t)` for `y ≥ 3`.
-/

namespace LowerBoundLogSeries

/-- The primes `p ≤ y` (as a finset of naturals). -/
noncomputable def primeSet (y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime

/-- `R(y) = Σ_{p ≤ y} 1 / p`. -/
noncomputable def recipPrimeSum (y : ℝ) : ℝ :=
  ∑ p ∈ primeSet y, 1 / (p : ℝ)

/-- `z_p(t) = (p : ℂ) ^ (-(1/2 + t * I))`, the complex power (cpow). -/
noncomputable def z (p : ℕ) (t : ℝ) : ℂ :=
  (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))

/-- `h(t) = ∏_{p ≤ y} (1 - z_p(t))`, the prime outer factor. -/
noncomputable def h (y : ℝ) (t : ℝ) : ℂ :=
  ∏ p ∈ primeSet y, (1 - z p t)

/-- `X(t) = Σ_{p ≤ y} re (z_p(t))`. -/
noncomputable def X (y : ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ primeSet y, (z p t).re

/-- Summability of the real tail terms `r ^ (n + 2) / (n + 2)` for `0 ≤ r < 1`. -/
theorem summable_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => r ^ (n + 2) / (n + 2 : ℝ) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => r ^ 2 * r ^ n) (fun n => by positivity) (fun n => ?_) ?_
  · have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hnum : 0 ≤ r ^ (n + 2) := pow_nonneg hr0 _
    calc r ^ (n + 2) / ((n : ℝ) + 2) ≤ r ^ (n + 2) / 1 :=
          div_le_div_of_nonneg_left hnum (by norm_num) hden
      _ = r ^ 2 * r ^ n := by rw [div_one, pow_add]; ring
  · exact (summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)

/-- Real tail bound: for `0 ≤ r ≤ 3 / 4`,
`Σ_{n ≥ 0} r ^ (n + 2) / (n + 2) ≤ r ^ 2 / 2 + (4 / 3) * r ^ 3`.
(The `m = 2` term is `r ^ 2 / 2`; the rest is at most
`(1 / 3) * r ^ 3 / (1 - r) ≤ (4 / 3) * r ^ 3` since `1 / (1 - r) ≤ 4`.) -/
theorem tsum_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) :
    (∑' n : ℕ, r ^ (n + 2) / (n + 2 : ℝ)) ≤ r ^ 2 / 2 + (4 / 3) * r ^ 3 := by
  have hr1 : r < 1 := by linarith
  have hsumm := summable_tail hr0 hr1
  have hsplit := (hsumm.sum_add_tsum_nat_add 1).symm
  rw [Finset.sum_range_one] at hsplit
  -- bound the shifted tail by a geometric series
  have hgeom_summ : Summable fun n : ℕ => ((1 / 3) * r ^ 3) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hshift_summ : Summable fun n : ℕ => r ^ (n + 1 + 2) / ((n + 1 : ℕ) + 2 : ℝ) :=
    (summable_nat_add_iff 1).mpr hsumm
  have htail : (∑' n : ℕ, r ^ (n + 1 + 2) / ((n + 1 : ℕ) + 2 : ℝ))
      ≤ (4 / 3) * r ^ 3 := by
    calc (∑' n : ℕ, r ^ (n + 1 + 2) / ((n + 1 : ℕ) + 2 : ℝ))
        ≤ ∑' n : ℕ, ((1 / 3) * r ^ 3) * r ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) hshift_summ hgeom_summ
          have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have hcast : (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 := by push_cast; ring
          rw [hcast]
          have hnum : 0 ≤ r ^ (n + 1 + 2) := pow_nonneg hr0 _
          calc r ^ (n + 1 + 2) / ((n : ℝ) + 3) ≤ r ^ (n + 1 + 2) / 3 :=
                div_le_div_of_nonneg_left hnum (by norm_num) hn
            _ = ((1 / 3) * r ^ 3) * r ^ n := by
                rw [show n + 1 + 2 = n + 3 from rfl, pow_add]; ring
      _ = ((1 / 3) * r ^ 3) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      _ ≤ (4 / 3) * r ^ 3 := by
          have h1r : (0 : ℝ) < 1 - r := by linarith
          have hinv : (1 - r)⁻¹ ≤ 4 := by
            rw [inv_le_iff_one_le_mul₀ h1r]
            linarith
          have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
          calc ((1 / 3) * r ^ 3) * (1 - r)⁻¹ ≤ ((1 / 3) * r ^ 3) * 4 :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (4 / 3) * r ^ 3 := by ring
  rw [hsplit]
  have h0 : r ^ (0 + 2) / ((0 : ℕ) + 2 : ℝ) = r ^ 2 / 2 := by norm_num
  rw [h0]
  linarith [htail]


/-- Norm of a tail term of the log series. -/
theorem norm_tail_term (w : ℂ) (n : ℕ) :
    ‖w ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℂ) + 1)‖ = ‖w‖ ^ (n + 2) / ((n : ℝ) + 2) := by
  have hcast : (((n + 1 : ℕ) : ℂ) + 1) = (((n + 2 : ℕ)) : ℂ) := by push_cast; ring
  rw [norm_div, norm_pow, hcast, Complex.norm_natCast]
  push_cast
  ring_nf

/-- Per-factor bound: for `‖z‖ ≤ 3 / 4`,
`|Real.log ‖1 - z‖ + z.re| ≤ ‖z‖ ^ 2 / 2 + (4 / 3) * ‖z‖ ^ 3`,
from `log ‖1 - z‖ = -re Σ_{m ≥ 1} z ^ m / m`. -/
theorem abs_log_norm_one_sub_add_re_le {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    |Real.log ‖1 - w‖ + w.re| ≤ ‖w‖ ^ 2 / 2 + (4 / 3) * ‖w‖ ^ 3 := by
  have hw1 : ‖w‖ < 1 := by linarith
  have hsum := Complex.hasSum_taylorSeries_neg_log' hw1
  have hsumm := hsum.summable
  have htsum : (∑' n : ℕ, w ^ (n + 1) / ((n : ℂ) + 1)) = -Complex.log (1 - w) :=
    hsum.tsum_eq
  have hsplit := (hsumm.sum_add_tsum_nat_add 1).symm
  rw [Finset.sum_range_one] at hsplit
  -- the `n = 0` term is `w`; call the rest `S`
  set S : ℂ := ∑' n : ℕ, w ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℂ) + 1) with hS
  have hfirst : w ^ (0 + 1) / (((0 : ℕ) : ℂ) + 1) = w := by simp
  rw [hfirst] at hsplit
  have hlog : Complex.log (1 - w) = -(w + S) := by
    have hcomb := hsplit.symm.trans htsum
    linear_combination hcomb
  have hre : Real.log ‖1 - w‖ + w.re = -S.re := by
    have h1 : Real.log ‖1 - w‖ = (Complex.log (1 - w)).re := (Complex.log_re _).symm
    rw [h1, hlog]
    simp
  rw [hre, abs_neg]
  -- bound `|S.re| ≤ ‖S‖ ≤ Σ' ‖terms‖ = Σ' r ^ (n+2) / (n+2)`
  have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hnorm_summ : Summable fun n : ℕ =>
      ‖w ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℂ) + 1)‖ := by
    have heq : (fun n : ℕ => ‖w ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℂ) + 1)‖)
        = fun n : ℕ => ‖w‖ ^ (n + 2) / (n + 2 : ℝ) := by
      funext n
      exact norm_tail_term w n
    rw [heq]
    exact summable_tail hr0 hw1
  calc |S.re| ≤ ‖S‖ := Complex.abs_re_le_norm S
    _ ≤ ∑' n : ℕ, ‖w ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℂ) + 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ = ∑' n : ℕ, ‖w‖ ^ (n + 2) / (n + 2 : ℝ) := by
        exact tsum_congr fun n => norm_tail_term w n
    _ ≤ ‖w‖ ^ 2 / 2 + (4 / 3) * ‖w‖ ^ 3 := tsum_tail_le hr0 hw


/-- Membership in `primeSet y` gives primality. -/
theorem prime_of_mem_primeSet {y : ℝ} {p : ℕ} (hp : p ∈ primeSet y) : Nat.Prime p := by
  exact (Finset.mem_filter.mp hp).2

/-- `‖z_p(t)‖ = (p : ℝ) ^ (-1/2 : ℝ)` for `p > 0`. -/
theorem norm_z {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖z p t‖ = (p : ℝ) ^ (-1 / 2 : ℝ) := by
  unfold z
  rw [Complex.norm_natCast_cpow_of_pos hp]
  congr 1
  simp
  ring_nf

/-- `‖z_p(t)‖ = (Real.sqrt p)⁻¹` for `p > 0`. -/
theorem norm_z_eq_inv_sqrt {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖z p t‖ = (Real.sqrt (p : ℝ))⁻¹ := by
  rw [norm_z hp t, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg p)]
  congr 1
  ring_nf

/-- `‖z_p(t)‖ ^ 2 = 1 / p` for `p > 0`. -/
theorem norm_z_sq {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖z p t‖ ^ 2 = 1 / (p : ℝ) := by
  rw [norm_z hp t, ← Real.rpow_natCast ((p : ℝ) ^ (-1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg p)]
  rw [show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by ring_nf, Real.rpow_neg_one, one_div]

/-- For prime `p`, `‖z_p(t)‖ ≤ 3 / 4` (since `‖z_p‖ ^ 2 = 1 / p ≤ 1 / 2 < 9 / 16`). -/
theorem norm_z_le {p : ℕ} (hp : Nat.Prime p) (t : ℝ) : ‖z p t‖ ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : ‖z p t‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [norm_z_sq hp.pos t]
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hp2
    have h34 : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by ring_nf
    rw [h34]
    linarith
  have := abs_le_of_sq_le_sq hsq (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- Telescoping step: for real `x ≥ 2`,
`(Real.sqrt x)⁻¹ ^ 3 ≤ 2 * ((Real.sqrt (x - 1))⁻¹ - (Real.sqrt x)⁻¹)`. -/
theorem inv_sqrt_cube_le {x : ℝ} (hx : 2 ≤ x) :
    (Real.sqrt x)⁻¹ ^ 3 ≤ 2 * ((Real.sqrt (x - 1))⁻¹ - (Real.sqrt x)⁻¹) := by
  set a := Real.sqrt (x - 1) with ha_def
  set b := Real.sqrt x with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x := Real.sq_sqrt (by linarith)
  have hdiff : (b - a) * (a + b) = 1 := by
    linear_combination hb2 - ha2
  have hab : a * b ≤ x + 1 := by
    have hsq : (a * b) ^ 2 ≤ (x + 1) ^ 2 := by
      have e : (a * b) ^ 2 = (x - 1) * x := by
        rw [mul_pow, ha2, hb2]
      rw [e]
      nlinarith [hx]
    have := abs_le_of_sq_le_sq hsq (by linarith : (0 : ℝ) ≤ x + 1)
    rwa [abs_of_nonneg (mul_nonneg ha.le hb.le)] at this
  have hkey : a * (a + b) ≤ 2 * x := by nlinarith [ha2, hab]
  -- cross-multiplied form: `a * b ≤ 2 * (b - a) * b ^ 3`
  have hcross : a * b ≤ 2 * (b - a) * b ^ 3 := by
    have hpos : (0 : ℝ) < a + b := by linarith
    refine le_of_mul_le_mul_right (a := a + b) ?_ hpos
    have h1 : a * b * (a + b) ≤ 2 * x * b := by
      have := mul_le_mul_of_nonneg_right hkey hb.le
      nlinarith [this]
    have h2 : 2 * x * b = 2 * (b - a) * b ^ 3 * (a + b) := by
      calc 2 * x * b = 2 * b ^ 3 := by rw [← hb2]; ring
        _ = 2 * b ^ 3 * ((b - a) * (a + b)) := by rw [hdiff]; ring
        _ = 2 * (b - a) * b ^ 3 * (a + b) := by ring
    linarith [h1, h2.le]
  have hrhs : 2 * (a⁻¹ - b⁻¹) = 2 * (b - a) / (a * b) := by
    field_simp
  rw [hrhs, inv_pow, ← one_div, div_le_div_iff₀ (pow_pos hb 3) (mul_pos ha hb)]
  nlinarith [hcross]

/-- Finite telescoping sum: `Σ_{k < N} (Real.sqrt (k + 2))⁻¹ ^ 3 ≤ 2`. -/
theorem sum_inv_sqrt_cube_range_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 2))⁻¹ ^ 3) ≤ 2 := by
  have stronger : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 2))⁻¹ ^ 3)
        ≤ 2 * (1 - (Real.sqrt ((N : ℝ) + 1))⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hterm := inv_sqrt_cube_le (x := (N : ℝ) + 2) (by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith)
      have e1 : (N : ℝ) + 2 - 1 = (N : ℝ) + 1 := by ring
      have e2 : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
      rw [e1] at hterm
      rw [e2]
      linarith [ih, hterm]
  refine (stronger N).trans ?_
  have hnonneg : 0 ≤ (Real.sqrt ((N : ℝ) + 1))⁻¹ := by positivity
  linarith

/-- `Σ_{p ≤ y} ‖z_p(t)‖ ^ 3 ≤ 2` (the `Σ p ^ (-3/2) ≤ 2` telescoping bound). -/
theorem sum_norm_z_cube_le (y : ℝ) (t : ℝ) :
    (∑ p ∈ primeSet y, ‖z p t‖ ^ 3) ≤ 2 := by
  have hsub : primeSet y ⊆ Finset.Icc 2 ⌊y⌋₊ := by
    intro p hp
    have hprime := prime_of_mem_primeSet hp
    have hmem := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_Icc] at hmem ⊢
    exact ⟨hprime.two_le, hmem.2⟩
  calc (∑ p ∈ primeSet y, ‖z p t‖ ^ 3)
      = ∑ p ∈ primeSet y, (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [norm_z_eq_inv_sqrt (prime_of_mem_primeSet hp).pos t]
    _ ≤ ∑ p ∈ Finset.Icc 2 ⌊y⌋₊, (Real.sqrt (p : ℝ))⁻¹ ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => by positivity)
    _ ≤ ∑ p ∈ Finset.Ico 2 (⌊y⌋₊ + 2), (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun p _ _ => by positivity)
        intro p hp
        rw [Finset.mem_Icc] at hp
        rw [Finset.mem_Ico]
        omega
    _ = ∑ k ∈ Finset.range ⌊y⌋₊, (Real.sqrt ((k : ℝ) + 2))⁻¹ ^ 3 := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_add _ 0 ⌊y⌋₊ 2]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
        push_cast
        ring
    _ ≤ 2 := sum_inv_sqrt_cube_range_le _


/-- For prime `p`, the factor `1 - z_p(t)` is nonzero. -/
theorem one_sub_z_ne_zero {p : ℕ} (hp : Nat.Prime p) (t : ℝ) :
    (1 : ℂ) - z p t ≠ 0 := by
  intro h0
  have hz1 : z p t = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖z p t‖ = 1 := by rw [hz1]; simp
  have hle := norm_z_le hp t
  linarith

/-- **Theorem 7a (unconditional).** For `y ≥ 2` and all `t`,
`|Real.log ‖h t‖ + X t| ≤ R(y) / 2 + 3`. -/
theorem abs_log_norm_h_add_X_le {y : ℝ} (_hy : 2 ≤ y) (t : ℝ) :
    |Real.log ‖h y t‖ + X y t| ≤ recipPrimeSum y / 2 + 3 := by
  have hlog : Real.log ‖h y t‖
      = ∑ p ∈ primeSet y, Real.log ‖1 - z p t‖ := by
    unfold h
    rw [norm_prod, Real.log_prod]
    intro p hp
    exact norm_ne_zero_iff.mpr
      (one_sub_z_ne_zero (prime_of_mem_primeSet hp) t)
  have hsum_eq : Real.log ‖h y t‖ + X y t
      = ∑ p ∈ primeSet y, (Real.log ‖1 - z p t‖ + (z p t).re) := by
    rw [hlog]
    unfold X
    rw [← Finset.sum_add_distrib]
  calc |Real.log ‖h y t‖ + X y t|
      ≤ ∑ p ∈ primeSet y, |Real.log ‖1 - z p t‖ + (z p t).re| := by
        rw [hsum_eq]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primeSet y, ((1 / (p : ℝ)) / 2 + (4 / 3) * ‖z p t‖ ^ 3) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprime := prime_of_mem_primeSet hp
        calc |Real.log ‖1 - z p t‖ + (z p t).re|
            ≤ ‖z p t‖ ^ 2 / 2 + (4 / 3) * ‖z p t‖ ^ 3 :=
              abs_log_norm_one_sub_add_re_le (norm_z_le hprime t)
          _ = (1 / (p : ℝ)) / 2 + (4 / 3) * ‖z p t‖ ^ 3 := by
              rw [norm_z_sq hprime.pos t]
    _ = recipPrimeSum y / 2
          + (4 / 3) * ∑ p ∈ primeSet y, ‖z p t‖ ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        unfold recipPrimeSum
        rw [Finset.sum_div]
    _ ≤ recipPrimeSum y / 2 + 3 := by
        have hcube := sum_norm_z_cube_le y t
        linarith

/-- **Theorem 7b (Lemma D1, conditional on Mertens).** Under the explicit
hypothesis `∃ M₀, ∀ y ≥ 3, R(y) ≤ Real.log (Real.log y) + M₀` (Mertens'
second theorem, upper side; a hypothesis, never an axiom), there is an
`M₀` such that with `C = Real.exp (3 + M₀ / 2)`, for all `y ≥ 3` and `t`,
`C⁻¹ * (Real.log y) ^ (-1/2 : ℝ) * Real.exp (-X t) ≤ ‖h t‖` and
`‖h t‖ ≤ C * (Real.log y) ^ (1/2 : ℝ) * Real.exp (-X t)`. -/
theorem lemmaD1_of_mertens
    (hM : ∃ M₀ : ℝ, ∀ y : ℝ, 3 ≤ y →
      recipPrimeSum y ≤ Real.log (Real.log y) + M₀) :
    ∃ M₀ : ℝ, ∀ y : ℝ, 3 ≤ y → ∀ t : ℝ,
      (Real.exp (3 + M₀ / 2))⁻¹ * (Real.log y) ^ (-1 / 2 : ℝ)
          * Real.exp (-X y t) ≤ ‖h y t‖
        ∧ ‖h y t‖ ≤ Real.exp (3 + M₀ / 2) * (Real.log y) ^ (1 / 2 : ℝ)
          * Real.exp (-X y t) := by
  obtain ⟨M₀, hM⟩ := hM
  refine ⟨M₀, fun y hy t => ?_⟩
  have h7a := abs_log_norm_h_add_X_le (y := y) (by linarith) t
  have hR := hM y hy
  have hbound : |Real.log ‖h y t‖ + X y t|
      ≤ (3 + M₀ / 2) + Real.log (Real.log y) / 2 :=
    h7a.trans (by linarith)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hh_pos : 0 < ‖h y t‖ := by
    rw [norm_pos_iff]
    unfold h
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      one_sub_z_ne_zero (prime_of_mem_primeSet hp) t
  have hexp_eq : ‖h y t‖ = Real.exp (Real.log ‖h y t‖) :=
    (Real.exp_log hh_pos).symm
  have hrpow_pos : (Real.log y) ^ (1 / 2 : ℝ)
      = Real.exp (Real.log (Real.log y) / 2) := by
    rw [Real.rpow_def_of_pos hlogy_pos]
    congr 1
    ring
  have hrpow_neg : (Real.log y) ^ (-1 / 2 : ℝ)
      = Real.exp (-(Real.log (Real.log y) / 2)) := by
    rw [Real.rpow_def_of_pos hlogy_pos]
    congr 1
    ring
  constructor
  · -- lower bound
    have hlog_ge : -X y t - (3 + M₀ / 2) - Real.log (Real.log y) / 2
        ≤ Real.log ‖h y t‖ := by linarith
    calc (Real.exp (3 + M₀ / 2))⁻¹ * (Real.log y) ^ (-1 / 2 : ℝ)
            * Real.exp (-X y t)
        = Real.exp (-X y t - (3 + M₀ / 2) - Real.log (Real.log y) / 2) := by
          rw [hrpow_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (Real.log ‖h y t‖) := Real.exp_le_exp.mpr hlog_ge
      _ = ‖h y t‖ := hexp_eq.symm
  · -- upper bound
    have hlog_le : Real.log ‖h y t‖
        ≤ -X y t + (3 + M₀ / 2) + Real.log (Real.log y) / 2 := by linarith
    calc ‖h y t‖ = Real.exp (Real.log ‖h y t‖) := hexp_eq
      _ ≤ Real.exp (-X y t + (3 + M₀ / 2) + Real.log (Real.log y) / 2) :=
          Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (3 + M₀ / 2) * (Real.log y) ^ (1 / 2 : ℝ)
            * Real.exp (-X y t) := by
          rw [hrpow_pos, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

#print axioms abs_log_norm_h_add_X_le
#print axioms lemmaD1_of_mertens

end LowerBoundLogSeries
