/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Intertwine
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# `Φ_{g₁}`, layer 7: the pointwise representative and strict injectivity

For `a ∈ ℓ²(ℕ₊)` and `x > 0` the series `F_a(x) = ∑ a_n e^{-π n² x²}` converges
absolutely (the coefficients are bounded and `e^{-π n² x²} ≤ e^{-π x² n}`), and
`Φ a = F_a` almost everywhere on `(0,∞)`: the partial sums converge to `Φ a` in `H`
(unconditional convergence of `∑ a_n e_n` in `ℓ²`), hence a subsequence converges
almost everywhere to `Φ a`, while they converge pointwise to `F_a`.

Strict injectivity follows: if `Φ a = 0` and `a_m` is the first nonzero coefficient,
then `e^{π m² x²} F_a(x) → a_m` as `x → ∞` (dominated convergence termwise), but
`F_a(x) = 0` for almost every `x`, hence for arbitrarily large `x`.
-/

noncomputable section

namespace GppPhiG1Injective

open GppPhiG1Gram GppPhiG1Operator MeasureTheory Filter Topology Set Real

/-- The pointwise representative `F_a(x) = ∑ₙ a_n e^{-π n² x²}`. -/
def Fa (a : L2seq) (x : ℝ) : ℂ := ∑' n : ℕ+, a n * gaussFn ((n : ℕ) : ℝ) x

theorem norm_apply_le (a : L2seq) (n : ℕ+) : ‖a n‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by norm_num) a n

theorem norm_gaussFn_le {x : ℝ} (n : ℕ+) :
    ‖gaussFn ((n : ℕ) : ℝ) x‖ ≤ Real.exp (-(π * x ^ 2)) ^ (n : ℕ) := by
  unfold gaussFn
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have : ((n : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by nlinarith
  have hx : 0 ≤ π * x ^ 2 := by positivity
  nlinarith

theorem summable_geom_pnat {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ+ => r ^ (n : ℕ)) :=
  (summable_geometric_of_lt_one h0 h1).comp_injective PNat.coe_injective

theorem summable_term (a : L2seq) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ+ => a n * gaussFn ((n : ℕ) : ℝ) x) := by
  have hr0 : 0 ≤ Real.exp (-(π * x ^ 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(π * x ^ 2)) < 1 := by
    have : 0 < π * x ^ 2 := by positivity
    calc Real.exp (-(π * x ^ 2)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  refine Summable.of_norm_bounded ((summable_geom_pnat hr0 hr1).mul_left ‖a‖) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_apply_le a n) (norm_gaussFn_le n) (norm_nonneg _) (norm_nonneg _)

/-- `Φ(c e_n) = c g_n`. -/
theorem Phi_single_smul (n : ℕ+) (c : ℂ) : Phi (lp.single 2 n c) = c • gL n := by
  apply ext_inner_right ℂ
  intro h
  rw [inner_Phi, lp.inner_single_left, T_apply, inner_smul_left]
  simp [mul_comm]

/-- Unconditional convergence: `Φ a = ∑ a_n g_n` in `H`. -/
theorem Phi_hasSum (a : L2seq) : HasSum (fun n : ℕ+ => a n • gL n) (Phi a) := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) a)
  have h2 := Phi.hasSum h
  simpa only [Phi_single_smul] using h2

theorem coeFn_sum_ae {ι : Type*} (S : Finset ι) (f : ι → H) :
    ((∑ i ∈ S, f i : H) : ℝ → ℂ) =ᵐ[μpos] fun x => ∑ i ∈ S, (f i : ℝ → ℂ) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μpos
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ S, f i), ih] with x h1 h2
    rw [h1, Finset.sum_insert hj]
    simp only [Pi.add_apply, h2]

theorem Phi_ae_eq_Fa (a : L2seq) : ∀ᵐ x ∂μpos, (Phi a : ℝ → ℂ) x = Fa a x := by
  have hP : Tendsto (fun S : Finset ℕ+ => ∑ n ∈ S, a n • gL n) atTop (𝓝 (Phi a)) :=
    Phi_hasSum a
  have hmeas := tendstoInMeasure_of_tendsto_Lp (μ := μpos) (p := 2) hP
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae'
  have hn_all : ∀ᵐ x ∂μpos, ∀ n : ℕ+,
      ((a n • gL n : H) : ℝ → ℂ) x = a n * gaussFn ((n : ℕ) : ℝ) x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_smul (a n) (gL n), gL_ae n] with x h1 h2
    rw [h1]
    simp [Pi.smul_apply, h2]
  have hall : ∀ᵐ x ∂μpos, ∀ S : Finset ℕ+,
      ((∑ n ∈ S, a n • gL n : H) : ℝ → ℂ) x = ∑ n ∈ S, a n * gaussFn ((n : ℕ) : ℝ) x := by
    rw [ae_all_iff]
    intro S
    filter_upwards [coeFn_sum_ae S (fun n => a n • gL n), hn_all] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun n _ => h2 n
  have hpos : ∀ᵐ x ∂μpos, 0 < x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hx
  filter_upwards [hall, hae, hpos] with x h1 h2 h3
  have h4 : Tendsto (fun S : Finset ℕ+ => ∑ n ∈ S, a n * gaussFn ((n : ℕ) : ℝ) x) atTop
      (𝓝 (Fa a x)) := (summable_term a h3).hasSum
  have h5 := h4.comp hns
  have h6 : Tendsto (fun i => ((∑ n ∈ ns i, a n • gL n : H) : ℝ → ℂ) x) atTop (𝓝 (Fa a x)) := by
    refine h5.congr fun i => ?_
    simp only [Function.comp_apply]
    exact (h1 (ns i)).symm
  exact tendsto_nhds_unique h2 h6

theorem exists_least {a : ℕ+ → ℂ} (h : ∃ n, a n ≠ 0) : ∃ m, a m ≠ 0 ∧ ∀ k < m, a k = 0 := by
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min {n | a n ≠ 0} h
  exact ⟨m, hm, fun k hk => by
    by_contra hk0
    exact hmin k hk0 hk⟩

/-- The rescaled terms `a_n e^{-π (n² - m²) x²}`. -/
def term (a : L2seq) (m : ℕ+) (x : ℝ) (n : ℕ+) : ℂ :=
  a n * ((Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2 - π * ((n : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ)

theorem scaled_eq (a : L2seq) (m : ℕ+) (x : ℝ) :
    ((Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) * Fa a x = ∑' n, term a m x n := by
  unfold Fa
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold term gaussFn
  rw [← mul_assoc, mul_comm _ (a n), mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3

theorem term_tendsto (a : L2seq) (m : ℕ+) (hlow : ∀ k < m, a k = 0) (n : ℕ+) :
    Tendsto (fun x : ℝ => term a m x n) atTop (𝓝 (if n = m then a m else 0)) := by
  rcases lt_trichotomy n m with h | h | h
  · have h0 : a n = 0 := hlow n h
    have hne : n ≠ m := h.ne
    simp [term, h0, hne]
  · subst h
    simp [term]
  · have hne : n ≠ m := h.ne'
    simp only [hne, ↓reduceIte]
    have hc : 0 < π * (((n : ℕ) : ℝ) ^ 2 - ((m : ℕ) : ℝ) ^ 2) := by
      have : ((m : ℕ) : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast h
      have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := by positivity
      have : ((m : ℕ) : ℝ) ^ 2 < ((n : ℕ) : ℝ) ^ 2 := by nlinarith
      have := Real.pi_pos
      nlinarith
    have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (two_ne_zero)
    have h2 : Tendsto (fun x : ℝ => π * (((n : ℕ) : ℝ) ^ 2 - ((m : ℕ) : ℝ) ^ 2) * x ^ 2)
        atTop atTop := h1.const_mul_atTop hc
    have h3 : Tendsto (fun x : ℝ => -(π * (((n : ℕ) : ℝ) ^ 2 - ((m : ℕ) : ℝ) ^ 2) * x ^ 2))
        atTop atBot := tendsto_neg_atTop_atBot.comp h2
    have h4 := Real.tendsto_exp_atBot.comp h3
    have h5 : Tendsto (fun x : ℝ => ((Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2 -
        π * ((n : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h6 := (Complex.continuous_ofReal.tendsto 0).comp h4
      simp only [Complex.ofReal_zero] at h6
      refine h6.congr fun x => ?_
      simp only [Function.comp_apply]
      congr 2
      ring
    simpa [term] using h5.const_mul (a n)

theorem term_bound (a : L2seq) (m : ℕ+) (hlow : ∀ k < m, a k = 0) {x : ℝ} (hx : 1 ≤ x) (n : ℕ+) :
    ‖term a m x n‖ ≤ ‖a‖ * (Real.exp (π * ((m : ℕ) : ℝ) ^ 2) * Real.exp (-π) ^ (n : ℕ)) := by
  have hbpos : 0 ≤ ‖a‖ * (Real.exp (π * ((m : ℕ) : ℝ) ^ 2) * Real.exp (-π) ^ (n : ℕ)) := by
    positivity
  rcases lt_or_ge n m with h | h
  · simpa [term, hlow n h] using hbpos
  · unfold term
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hn : ((m : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h
    have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
    have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hpi := Real.pi_pos
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hmn : ((m : ℕ) : ℝ) ^ 2 ≤ ((n : ℕ) : ℝ) ^ 2 := by nlinarith
    have hexp : Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2 - π * ((n : ℕ) : ℝ) ^ 2 * x ^ 2) ≤
        Real.exp (π * ((m : ℕ) : ℝ) ^ 2) * Real.exp (-π) ^ (n : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ (((n : ℕ) : ℝ) ^ 2 - ((m : ℕ) : ℝ) ^ 2) * (x ^ 2 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : ((n : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by nlinarith
      have h3 := mul_nonneg hpi.le h1
      nlinarith
    exact mul_le_mul (norm_apply_le a n) hexp (Real.exp_pos _).le (norm_nonneg _)

theorem summable_bound (a : L2seq) (m : ℕ+) :
    Summable (fun n : ℕ+ => ‖a‖ * (Real.exp (π * ((m : ℕ) : ℝ) ^ 2) * Real.exp (-π) ^ (n : ℕ))) := by
  have hr1 : Real.exp (-π) < 1 := by
    calc Real.exp (-π) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  exact ((summable_geom_pnat (Real.exp_pos _).le hr1).mul_left _).mul_left _

/-- The rescaled representative converges to the first nonzero coefficient. -/
theorem scaled_tendsto (a : L2seq) (m : ℕ+) (hlow : ∀ k < m, a k = 0) :
    Tendsto (fun x : ℝ => ((Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) * Fa a x)
      atTop (𝓝 (a m)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun x n => term a m x n)
    (g := fun n => if n = m then a m else 0) (summable_bound a m)
    (term_tendsto a m hlow)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx n
      exact term_bound a m hlow hx n)
  have e : ∑' n : ℕ+, (if n = m then a m else 0) = a m := by
    simp
  rw [e] at h
  refine h.congr fun x => ?_
  exact (scaled_eq a m x).symm

/-- **Strict injectivity.** `Φ` is injective. -/
theorem Phi_injective : Function.Injective Phi := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hex : ∃ n, a n ≠ 0 := by
    by_contra h
    exact hne (lp.ext (funext fun n => by_contra fun hn => h ⟨n, hn⟩))
  obtain ⟨m, hm, hlow⟩ := exists_least (a := fun n => a n) hex
  have hlim := scaled_tendsto a m hlow
  have hz : ∀ᵐ x ∂μpos, Fa a x = 0 := by
    filter_upwards [Phi_ae_eq_Fa a, Lp.coeFn_zero ℂ 2 μpos] with x h1 h2
    rw [← h1, ha]
    simpa using h2
  have hev : ∀ᶠ x in atTop, ((Real.exp (π * ((m : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) * Fa a x ≠ 0 :=
    hlim.eventually_ne hm
  have hfreq : ∃ᶠ x in atTop, Fa a x = 0 := by
    intro hcon
    rw [eventually_atTop] at hcon
    obtain ⟨M, hM⟩ := hcon
    have hnull : μpos {x | ¬ Fa a x = 0} = 0 := by
      rw [← ae_iff]
      exact hz
    have hsub : Ioi (max M 0) ⊆ {x | ¬ Fa a x = 0} := fun x hx =>
      hM x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx))
    have h0 : μpos (Ioi (max M 0)) = 0 := measure_mono_null hsub hnull
    rw [Measure.restrict_apply measurableSet_Ioi] at h0
    have hset : Ioi (max M 0) ∩ Ioi 0 = Ioi (max M 0) := by
      ext x
      simp only [mem_inter_iff, mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt (le_max_right _ _) h⟩⟩
    rw [hset, Real.volume_Ioi] at h0
    exact ENNReal.top_ne_zero h0
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually hev).exists
  exact hx2 (by rw [hx1, mul_zero])

end GppPhiG1Injective
