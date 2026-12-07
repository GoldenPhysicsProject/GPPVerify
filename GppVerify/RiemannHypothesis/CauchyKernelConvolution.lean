/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Cauchy kernel semigroup

For `a > 0` the Cauchy (Poisson) kernel of width `a` is `κ_a(x) = (a/π)/(a² + x²)`.
This module proves, by partial fractions and an explicit antiderivative (no Fourier analysis):

* `integral_kappa`: `∫ κ_a = 1`;
* `kappa_conv`: `∫ κ_a(t − u) κ_b(u) du = κ_{a+b}(t)` for `a, b > 0` (the semigroup law).

This is "piece A" of build order 1 (the archimedean half of `e_corr`): Poisson smoothing of the
digamma series takes the width `2c` kernel of `Re 1/(c + it/2)` to the width `2(c + ¼)` kernel.

## Proof

The integrand `κ_a(t−u) κ_b(u) = (ab/π²) / ((a² + (u−t)²)(b² + u²))` splits into
`(A u + B)/(b² + u²) + (−A (u − t) + (D − A t))/(a² + (u − t)²)` (`pf_exists`, with
`Δ = ((a−b)² + t²)((a+b)² + t²)`, `A = 2t/Δ`, `B = (a² − b² + t²)/Δ`, `D = (−a² + b² + 3t²)/Δ`).
The antiderivative `antideriv` has two `log` terms that cancel in the limits at `±∞`
(`log_part_tendsto`) and two `arctan` terms giving `π (B/b + (D − A t)/a)`; then
`a·B + b·(D − A t) = (a + b)/((a + b)² + t²)`. The one degenerate point `a = b`, `t = 0`
(`Δ = 0`, a double pole) is `kappa_conv_degenerate`, from `∫ 1/(a² + u²)² = π/(2a³)`.
-/

open MeasureTheory Filter Topology Real

namespace GppCauchyConvolution

/-- The Cauchy kernel of width `a`. -/
noncomputable def kappa (a x : ℝ) : ℝ := (a / π) / (a ^ 2 + x ^ 2)

lemma kappa_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    kappa a x = (1 / (π * a)) * (1 + (x / a) ^ 2)⁻¹ := by
  have ha' : a ≠ 0 := ha.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : (1 + (x / a) ^ 2) = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp
  unfold kappa
  rw [h1, inv_div]
  have h2 : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

theorem kappa_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < kappa a x := by
  unfold kappa; positivity

theorem integrable_kappa {a : ℝ} (ha : 0 < a) : Integrable (kappa a) := by
  have h := (Integrable.comp_div integrable_inv_one_add_sq ha.ne').const_mul (1 / (π * a))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [kappa_eq ha]

theorem integral_kappa {a : ℝ} (ha : 0 < a) : ∫ x, kappa a x = 1 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ x, kappa a x = (1 / (π * a)) * (fun y : ℝ => (1 + y ^ 2)⁻¹) (x / a) :=
    fun x => kappa_eq ha x
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, abs_of_pos ha]
  simp only [smul_eq_mul]
  field_simp


lemma pf_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ)
    (hΔ : 0 < ((a - b) ^ 2 + t ^ 2) * ((a + b) ^ 2 + t ^ 2)) :
    ∃ A B D : ℝ,
      (∀ u : ℝ, 1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2)) =
        (A * u + B) / (b ^ 2 + u ^ 2) + (-A * (u - t) + (D - A * t)) / (a ^ 2 + (u - t) ^ 2)) ∧
      a * B + b * (D - A * t) = (a + b) / ((a + b) ^ 2 + t ^ 2) := by
  have h1 : (a - b) ^ 2 + t ^ 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hΔ; exact lt_irrefl _ hΔ
  have h2 : (a + b) ^ 2 + t ^ 2 ≠ 0 := by positivity
  refine ⟨2 * t / (((a - b) ^ 2 + t ^ 2) * ((a + b) ^ 2 + t ^ 2)),
    (a ^ 2 - b ^ 2 + t ^ 2) / (((a - b) ^ 2 + t ^ 2) * ((a + b) ^ 2 + t ^ 2)),
    (-a ^ 2 + b ^ 2 + 3 * t ^ 2) / (((a - b) ^ 2 + t ^ 2) * ((a + b) ^ 2 + t ^ 2)), ?_, ?_⟩
  · intro u
    have h3 : a ^ 2 + (u - t) ^ 2 ≠ 0 := by positivity
    have h4 : b ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · field_simp
    ring


/-- The ratio `(b² + u²)/(a² + (u − t)²)` tends to `1` along any filter on which `u⁻¹ → 0`. -/
lemma ratio_tendsto {a b t : ℝ} (ha : 0 < a) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (hne : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u : ℝ => (b ^ 2 + u ^ 2) / (a ^ 2 + (u - t) ^ 2)) l (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ => (b ^ 2 * (u⁻¹) ^ 2 + 1) /
      (a ^ 2 * (u⁻¹) ^ 2 + (1 - t * u⁻¹) ^ 2)) l (𝓝 ((b ^ 2 * 0 ^ 2 + 1) /
      (a ^ 2 * 0 ^ 2 + (1 - t * 0) ^ 2))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact ((hl.pow 2).const_mul _).add_const 1
    · exact ((hl.pow 2).const_mul _).add (((hl.const_mul t).const_sub 1).pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    sub_zero, one_pow, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hne] with u hu
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : a ^ 2 + (u - t) ^ 2 ≠ 0 := by positivity
  have h4 : a ^ 2 * (u⁻¹) ^ 2 + (1 - t * u⁻¹) ^ 2 ≠ 0 := by
    have : a ^ 2 * (u⁻¹) ^ 2 + (1 - t * u⁻¹) ^ 2 = (a ^ 2 + (u - t) ^ 2) / u ^ 2 := by
      field_simp
    rw [this]; exact div_ne_zero h3 hu2
  field_simp


/-- The antiderivative of the partial-fraction form. -/
noncomputable def antideriv (a b t A B D : ℝ) (u : ℝ) : ℝ :=
  (A / 2) * (Real.log (b ^ 2 + u ^ 2) - Real.log (a ^ 2 + (u - t) ^ 2)) +
    (B / b) * Real.arctan (u / b) + ((D - A * t) / a) * Real.arctan ((u - t) / a)

lemma hasDerivAt_antideriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t A B D u : ℝ) :
    HasDerivAt (antideriv a b t A B D)
      ((A * u + B) / (b ^ 2 + u ^ 2) + (-A * (u - t) + (D - A * t)) / (a ^ 2 + (u - t) ^ 2)) u := by
  have hb' : b ≠ 0 := hb.ne'
  have ha' : a ≠ 0 := ha.ne'
  have h3 : a ^ 2 + (u - t) ^ 2 ≠ 0 := by positivity
  have h4 : b ^ 2 + u ^ 2 ≠ 0 := by positivity
  have f1 : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (b ^ 2)
  have f2 : HasDerivAt (fun u : ℝ => a ^ 2 + (u - t) ^ 2) (2 * (u - t)) u := by
    have := ((hasDerivAt_id u).sub_const t).pow 2
    simpa using this.const_add (a ^ 2)
  have l1 := f1.log h4
  have l2 := f2.log h3
  have r1 : HasDerivAt (fun u : ℝ => Real.arctan (u / b)) (1 / (1 + (u / b) ^ 2) * (1 / b)) u := by
    simpa using ((hasDerivAt_id u).div_const b).arctan
  have r2 : HasDerivAt (fun u : ℝ => Real.arctan ((u - t) / a))
      (1 / (1 + ((u - t) / a) ^ 2) * (1 / a)) u := by
    simpa using (((hasDerivAt_id u).sub_const t).div_const a).arctan
  have hG := (((l1.sub l2).const_mul (A / 2)).add (r1.const_mul (B / b))).add
    (r2.const_mul ((D - A * t) / a))
  have hfun : antideriv a b t A B D = fun u : ℝ =>
      A / 2 * (Real.log (b ^ 2 + u ^ 2) - Real.log (a ^ 2 + (u - t) ^ 2)) +
        B / b * Real.arctan (u / b) + (D - A * t) / a * Real.arctan ((u - t) / a) := by
    funext u; rfl
  rw [hfun]
  refine hG.congr_deriv ?_
  field_simp
  ring


lemma log_part_tendsto {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (hne : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u : ℝ => Real.log (b ^ 2 + u ^ 2) - Real.log (a ^ 2 + (u - t) ^ 2)) l (𝓝 0) := by
  have h := (ratio_tendsto (b := b) (t := t) ha hl hne).log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr (fun u => ?_)
  have h3 : a ^ 2 + (u - t) ^ 2 ≠ 0 := by positivity
  have h4 : b ^ 2 + u ^ 2 ≠ 0 := by positivity
  exact Real.log_div h4 h3

lemma tendsto_antideriv_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t A B D : ℝ) :
    Tendsto (antideriv a b t A B D) atTop
      (𝓝 ((B / b) * (π / 2) + ((D - A * t) / a) * (π / 2))) := by
  have hlog := log_part_tendsto (a := a) (b := b) (t := t) ha hb tendsto_inv_atTop_zero
    (eventually_ne_atTop 0)
  have h1 : Tendsto (fun u : ℝ => Real.arctan (u / b)) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hb)
  have h2 : Tendsto (fun u : ℝ => Real.arctan ((u - t) / a)) atTop (𝓝 (π / 2)) := by
    refine (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.atTop_div_const ha ?_)
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
  have := (((hlog.const_mul (A / 2)).add (h1.const_mul (B / b))).add (h2.const_mul ((D - A * t) / a)))
  have e : (A / 2 * 0 + B / b * (π / 2) + (D - A * t) / a * (π / 2)) =
      ((B / b) * (π / 2) + ((D - A * t) / a) * (π / 2)) := by ring
  rw [e] at this
  exact this

lemma tendsto_antideriv_atBot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t A B D : ℝ) :
    Tendsto (antideriv a b t A B D) atBot
      (𝓝 (-((B / b) * (π / 2) + ((D - A * t) / a) * (π / 2)))) := by
  have hlog := log_part_tendsto (a := a) (b := b) (t := t) ha hb tendsto_inv_atBot_zero
    (eventually_ne_atBot 0)
  have h1 : Tendsto (fun u : ℝ => Real.arctan (u / b)) atBot (𝓝 (-(π / 2))) :=
    (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hb)
  have h2 : Tendsto (fun u : ℝ => Real.arctan ((u - t) / a)) atBot (𝓝 (-(π / 2))) := by
    refine (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.atBot_div_const ha ?_)
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-t) tendsto_id
  have := (((hlog.const_mul (A / 2)).add (h1.const_mul (B / b))).add (h2.const_mul ((D - A * t) / a)))
  have e : (A / 2 * 0 + B / b * -(π / 2) + (D - A * t) / a * -(π / 2)) =
      -((B / b) * (π / 2) + ((D - A * t) / a) * (π / 2)) := by ring
  rw [e] at this
  exact this


lemma integrable_f {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Integrable (fun u : ℝ => 1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2))) := by
  have hb' : b ≠ 0 := hb.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  refine Integrable.mono' (g := fun u => (1 / a ^ 2) * (π / b) * kappa b u)
    ((integrable_kappa hb).const_mul _) ?_ ?_
  · exact (continuous_const.div (by fun_prop) (fun u => by positivity)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    have h3 : 0 < a ^ 2 + (u - t) ^ 2 := by positivity
    have h4 : 0 < b ^ 2 + u ^ 2 := by positivity
    have e : (1 / a ^ 2) * (π / b) * kappa b u = (1 / a ^ 2) * (1 / (b ^ 2 + u ^ 2)) := by
      unfold kappa; field_simp
    rw [e, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : a ^ 2 ≤ a ^ 2 + (u - t) ^ 2 := by nlinarith [sq_nonneg (u - t)]
    have e2 : (1 / a ^ 2) * (1 / (b ^ 2 + u ^ 2)) = 1 / (a ^ 2 * (b ^ 2 + u ^ 2)) := by
      field_simp
    rw [e2]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right this h4.le)

theorem integral_f {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t A B D : ℝ)
    (hpf : ∀ u : ℝ, 1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2)) =
      (A * u + B) / (b ^ 2 + u ^ 2) + (-A * (u - t) + (D - A * t)) / (a ^ 2 + (u - t) ^ 2)) :
    ∫ u : ℝ, 1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2)) = π * (B / b + (D - A * t) / a) := by
  have h := integral_of_hasDerivAt_of_tendsto
    (f := antideriv a b t A B D) (f' := fun u : ℝ => 1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2)))
    (fun u => (hasDerivAt_antideriv ha hb t A B D u).congr_deriv (hpf u).symm)
    (integrable_f ha hb t) (tendsto_antideriv_atBot ha hb t A B D)
    (tendsto_antideriv_atTop ha hb t A B D)
  rw [h]; ring

theorem kappa_conv_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ)
    (hΔ : 0 < ((a - b) ^ 2 + t ^ 2) * ((a + b) ^ 2 + t ^ 2)) :
    ∫ u : ℝ, kappa a (t - u) * kappa b u = kappa (a + b) t := by
  obtain ⟨A, B, D, hpf, hcomb⟩ := pf_exists ha hb t hΔ
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have e : ∀ u : ℝ, kappa a (t - u) * kappa b u =
      (a * b / π ^ 2) * (1 / ((a ^ 2 + (u - t) ^ 2) * (b ^ 2 + u ^ 2))) := by
    intro u
    have h3 : a ^ 2 + (u - t) ^ 2 ≠ 0 := by positivity
    have h4 : b ^ 2 + u ^ 2 ≠ 0 := by positivity
    have : (t - u) ^ 2 = (u - t) ^ 2 := by ring
    unfold kappa
    rw [this]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, integral_f ha hb t A B D hpf]
  have h5 : (a + b) ^ 2 + t ^ 2 ≠ 0 := by positivity
  have : a * b / π ^ 2 * (π * (B / b + (D - A * t) / a)) = (a * B + b * (D - A * t)) / π := by
    field_simp
  rw [this, hcomb]
  unfold kappa
  field_simp

/-! ### The degenerate point `a = b`, `t = 0` (a double pole) -/

lemma frac_tendsto {a : ℝ} (ha : 0 < a) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0)) (hne : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (fun u : ℝ => u / (a ^ 2 + u ^ 2)) l (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u⁻¹ / (a ^ 2 * (u⁻¹) ^ 2 + 1)) l (𝓝 (0 / (a ^ 2 * 0 ^ 2 + 1))) :=
    hl.div (((hl.pow 2).const_mul _).add_const 1) (by norm_num)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hne] with u hu
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : a ^ 2 + u ^ 2 ≠ 0 := by positivity
  have h4 : a ^ 2 * (u⁻¹) ^ 2 + 1 ≠ 0 := by positivity
  field_simp

noncomputable def antideriv2 (a u : ℝ) : ℝ :=
  u / (2 * a ^ 2 * (a ^ 2 + u ^ 2)) + Real.arctan (u / a) / (2 * a ^ 3)

lemma hasDerivAt_antideriv2 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (antideriv2 a) (1 / (a ^ 2 + u ^ 2) ^ 2) u := by
  have ha' : a ≠ 0 := ha.ne'
  have h4 : a ^ 2 + u ^ 2 ≠ 0 := by positivity
  have f1 : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (a ^ 2)
  have q : HasDerivAt (fun u : ℝ => u / (2 * a ^ 2 * (a ^ 2 + u ^ 2)))
      ((1 * (2 * a ^ 2 * (a ^ 2 + u ^ 2)) - u * (2 * a ^ 2 * (2 * u))) /
        (2 * a ^ 2 * (a ^ 2 + u ^ 2)) ^ 2) u := by
    exact (hasDerivAt_id' u).div ((f1.const_mul (2 * a ^ 2))) (by positivity)
  have r : HasDerivAt (fun u : ℝ => Real.arctan (u / a) / (2 * a ^ 3))
      (1 / (1 + (u / a) ^ 2) * (1 / a) / (2 * a ^ 3)) u := by
    simpa using (((hasDerivAt_id u).div_const a).arctan).div_const (2 * a ^ 3)
  have hfun : antideriv2 a = fun u : ℝ => u / (2 * a ^ 2 * (a ^ 2 + u ^ 2)) +
      Real.arctan (u / a) / (2 * a ^ 3) := by funext u; rfl
  rw [hfun]
  refine (q.add r).congr_deriv ?_
  field_simp
  ring

lemma tendsto_antideriv2_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (antideriv2 a) atTop (𝓝 ((π / 2) / (2 * a ^ 3))) := by
  have h0 := (frac_tendsto ha tendsto_inv_atTop_zero (eventually_ne_atTop 0)).div_const (2 * a ^ 2)
  have h1 : Tendsto (fun u : ℝ => Real.arctan (u / a) / (2 * a ^ 3)) atTop
      (𝓝 ((π / 2) / (2 * a ^ 3))) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const ha)).div_const _
  have := h0.add h1
  have e : (0 / (2 * a ^ 2) + (π / 2) / (2 * a ^ 3)) = (π / 2) / (2 * a ^ 3) := by ring
  rw [e] at this
  refine this.congr (fun u => ?_)
  have h3 : a ^ 2 + u ^ 2 ≠ 0 := by positivity
  have ha' : a ≠ 0 := ha.ne'
  simp only [antideriv2]
  field_simp

lemma tendsto_antideriv2_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (antideriv2 a) atBot (𝓝 (-((π / 2) / (2 * a ^ 3)))) := by
  have h0 := (frac_tendsto ha tendsto_inv_atBot_zero (eventually_ne_atBot 0)).div_const (2 * a ^ 2)
  have h1 : Tendsto (fun u : ℝ => Real.arctan (u / a) / (2 * a ^ 3)) atBot
      (𝓝 (-(π / 2) / (2 * a ^ 3))) :=
    ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atBot_div_const ha)).div_const _
  have := h0.add h1
  have e : (0 / (2 * a ^ 2) + -(π / 2) / (2 * a ^ 3)) = -((π / 2) / (2 * a ^ 3)) := by ring
  rw [e] at this
  refine this.congr (fun u => ?_)
  have h3 : a ^ 2 + u ^ 2 ≠ 0 := by positivity
  have ha' : a ≠ 0 := ha.ne'
  simp only [antideriv2]
  field_simp

lemma integrable_sq_inv {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => 1 / (a ^ 2 + u ^ 2) ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have ha' : a ≠ 0 := ha.ne'
  refine Integrable.mono' (g := fun u => (1 / a ^ 2) * (π / a) * kappa a u)
    ((integrable_kappa ha).const_mul _) ?_ ?_
  · exact (continuous_const.div (by fun_prop) (fun u => by positivity)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    have h4 : 0 < a ^ 2 + u ^ 2 := by positivity
    have e : (1 / a ^ 2) * (π / a) * kappa a u = 1 / (a ^ 2 * (a ^ 2 + u ^ 2)) := by
      unfold kappa; field_simp
    rw [e, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : a ^ 2 ≤ a ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right this h4.le]

theorem integral_sq_inv {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, 1 / (a ^ 2 + u ^ 2) ^ 2 = π / (2 * a ^ 3) := by
  have h := integral_of_hasDerivAt_of_tendsto (f := antideriv2 a)
    (f' := fun u : ℝ => 1 / (a ^ 2 + u ^ 2) ^ 2) (hasDerivAt_antideriv2 ha)
    (integrable_sq_inv ha) (tendsto_antideriv2_atBot ha) (tendsto_antideriv2_atTop ha)
  rw [h]; ring

theorem kappa_conv_degenerate {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, kappa a (0 - u) * kappa a u = kappa (a + a) 0 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have ha' : a ≠ 0 := ha.ne'
  have e : ∀ u : ℝ, kappa a (0 - u) * kappa a u = (a ^ 2 / π ^ 2) * (1 / (a ^ 2 + u ^ 2) ^ 2) := by
    intro u
    have h4 : a ^ 2 + u ^ 2 ≠ 0 := by positivity
    have : (0 - u) ^ 2 = u ^ 2 := by ring
    unfold kappa
    rw [this]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, integral_sq_inv ha]
  unfold kappa
  field_simp
  ring

/-- **The Cauchy kernel semigroup law.** -/
theorem kappa_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ∫ u : ℝ, kappa a (t - u) * kappa b u = kappa (a + b) t := by
  by_cases h : ((a - b) ^ 2 + t ^ 2) = 0
  · have hab : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg t]
    subst hab; subst ht
    exact kappa_conv_degenerate ha
  · have h1 : 0 < (a - b) ^ 2 + t ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    exact kappa_conv_aux ha hb t (mul_pos h1 (by positivity))


end GppCauchyConvolution

#print axioms GppCauchyConvolution.integrable_kappa
#print axioms GppCauchyConvolution.integral_kappa
#print axioms GppCauchyConvolution.integral_sq_inv
#print axioms GppCauchyConvolution.kappa_conv_aux
#print axioms GppCauchyConvolution.kappa_conv_degenerate
#print axioms GppCauchyConvolution.kappa_conv
