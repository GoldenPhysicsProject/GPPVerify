/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.CauchyKernelConvolution
import GppVerify.RiemannHypothesis.DigammaGaussSeries
import GppVerify.RiemannHypothesis.ArchimedeanFrequencySplit
import GppVerify.RiemannHypothesis.PacketPairingWeilForm

/-!
# Cauchy smoothing of the digamma series: `P * ρ̄ = Re ψ(½ + iτ/2) − log π`

The archimedean half of `e_corr` (build order 1, piece B). With `P = κ_{1/2}`,
`P(x) = (1/2π)/(¼ + x²)`, the pairing weight `ρ̄(t) = Re ψ(¼ + it/2) − log π` satisfies

* `conv_re_digamma`: `∫ κ_{1/2}(τ − t) · Re ψ(¼ + it/2) dt = Re ψ(½ + iτ/2)`;
* `conv_rhoBar`: `∫ κ_{1/2}(τ − t) · ρ̄(t) dt = Re ψ(½ + iτ/2) − log π`.

## Proof

Read `Re ψ` off the in-tree Gauss series (`re_digamma_series`):
`Re ψ(¼ + it/2) = −γ − c₀(t) + Σ_n term n t` with `term n t = 1/(n+1) − c/(c² + t²/4)`,
`c = n + 5/4`. Since `c/(c² + t²/4) = 2π κ_{2c}(t)` (`re_inv_kappa`), the semigroup law
`κ_{1/2} * κ_{2c} = κ_{2c+1/2}` of `GppCauchyConvolution.kappa_conv` shifts `c ↦ c + ¼`
(`conv_re`, `integral_shift_term`): termwise `κ_{1/2} * term n = termHalf n`, the `n`-th Gauss
summand of `Re ψ(½ + iτ/2)`. The pole term `c₀` (`c = ¼`) goes to the pole term `c = ½`, and the
constant `−γ` is fixed since `∫ κ_{1/2} = 1` (`mass_shift`).

The interchange of `Σ_n` and `∫` is Mathlib's `integral_tsum_of_summable_integral_norm`. Its
hypotheses are: each `κ_{1/2}(τ − ·) · term n` is integrable (`term n` is continuous and bounded by
`1/(n+1)`), and `Σ_n ∫ κ_{1/2}(τ − t) · term n t dt = Σ_n termHalf n τ` converges, by
`termHalf n τ ≤ (½ + τ²/4)/(n+1)²` (`termHalf_le`). The integrability of the full sum
`Σ_n κ_{1/2}(τ − ·) · term n` is `integrable_tsum_shiftTerm`, by `lintegral_tsum`. The
domination `term n t ≤ (1 + |t|)^{1/2}/(n+1)^{3/2}` (`term_le`) gives summability at each `t`
(`summable_term`).
-/

open MeasureTheory Filter Topology Real GppCauchyConvolution GppArchimedeanFrequencySplit
  GppPacketPairing

namespace GppDigammaCauchy

/-- The `n`-th summand of the Gauss series, real part: `1/m − c/(c² + t²/4)` with `m = n + 1`,
`c = m + ¼`. -/
noncomputable def term (n : ℕ) (t : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)

lemma term_eq (n : ℕ) (t : ℝ) :
    term n t = (((n : ℝ) + 5 / 4) + t ^ 2) / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 5 / 4) ^ 2 + t ^ 2)) := by
  unfold term
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 ≠ 0 := by positivity
  have h3 : 4 * ((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

lemma term_nonneg (n : ℕ) (t : ℝ) : 0 ≤ term n t := by
  rw [term_eq]; positivity

/-- The domination: `term n t ≤ (1 + |t|)^{1/2} / (n+1)^{3/2}`. -/
lemma term_le (n : ℕ) (t : ℝ) :
    term n t ≤ (1 + |t|) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hmpos : 0 < m := by linarith
  set s : ℝ := |t| with hs
  have hs0 : 0 ≤ s := abs_nonneg t
  have hts : t ^ 2 = s ^ 2 := (sq_abs t).symm
  rw [term_eq]
  have hc : (n : ℝ) + 5 / 4 = m + 1 / 4 := by rw [hm]; ring
  rw [hc, hts]
  -- both sides are nonnegative; compare squares
  have hrhs : 0 < (1 + s) ^ (1 / 2 : ℝ) / m ^ (3 / 2 : ℝ) := by positivity
  have hlhs : 0 ≤ ((m + 1 / 4) + s ^ 2) / (m * (4 * (m + 1 / 4) ^ 2 + s ^ 2)) := by positivity
  apply le_of_sq_le_sq _ hrhs.le
  have e1 : ((1 + s) ^ (1 / 2 : ℝ) / m ^ (3 / 2 : ℝ)) ^ 2 = (1 + s) / m ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [e1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  -- the polynomial inequality `(c + s²)² m ≤ (1 + s)(4c² + s²)²` with `c = m + ¼ ≥ m ≥ 1`
  set c : ℝ := m + 1 / 4 with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; linarith
  have hmc : m ≤ c := by rw [hcdef]; linarith
  have hc0 : 0 ≤ c := by linarith
  have h1 : (c + s ^ 2) ^ 2 ≤ 2 * c ^ 2 + 2 * s ^ 4 := by nlinarith [sq_nonneg (c - s ^ 2)]
  have h2 : (c + s ^ 2) ^ 2 * m ≤ (2 * c ^ 2 + 2 * s ^ 4) * m :=
    mul_le_mul_of_nonneg_right h1 hmpos.le
  have h3 : (2 * c ^ 2 + 2 * s ^ 4) * m ≤ 2 * c ^ 3 + 2 * s ^ 4 * c := by
    have := mul_le_mul_of_nonneg_left hmc (by positivity : (0 : ℝ) ≤ 2 * c ^ 2 + 2 * s ^ 4)
    have e : (2 * c ^ 2 + 2 * s ^ 4) * c = 2 * c ^ 3 + 2 * s ^ 4 * c := by ring
    linarith
  have h4 : 2 * c ^ 3 ≤ 16 * c ^ 4 := by
    have e : 16 * c ^ 4 - 2 * c ^ 3 = 2 * c ^ 3 * (8 * c - 1) := by ring
    have : 0 ≤ 2 * c ^ 3 * (8 * c - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h5 : 2 * s ^ 4 * c ≤ s ^ 5 + 8 * c ^ 2 * s ^ 3 := by
    have e : s ^ 5 + 8 * c ^ 2 * s ^ 3 - 2 * s ^ 4 * c = s ^ 3 * ((s - c) ^ 2 + 7 * c ^ 2) := by ring
    have : 0 ≤ s ^ 3 * ((s - c) ^ 2 + 7 * c ^ 2) := by positivity
    linarith
  have h6 : 16 * c ^ 4 + s ^ 5 + 8 * c ^ 2 * s ^ 3 ≤ (1 + s) * (4 * c ^ 2 + s ^ 2) ^ 2 := by
    have e : (1 + s) * (4 * c ^ 2 + s ^ 2) ^ 2 - (16 * c ^ 4 + s ^ 5 + 8 * c ^ 2 * s ^ 3) =
        8 * c ^ 2 * s ^ 2 + s ^ 4 + 16 * c ^ 4 * s := by ring
    have : 0 ≤ 8 * c ^ 2 * s ^ 2 + s ^ 4 + 16 * c ^ 4 * s := by positivity
    linarith
  have key : (c + s ^ 2) ^ 2 * m ≤ (1 + s) * (4 * c ^ 2 + s ^ 2) ^ 2 := by linarith
  have key2 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ m ^ 2)
  have hn : ((n : ℝ) + 1) = m := hm.symm
  rw [hn]
  calc (c + s ^ 2) ^ 2 * m ^ 3 = m ^ 2 * ((c + s ^ 2) ^ 2 * m) := by ring
    _ ≤ m ^ 2 * ((1 + s) * (4 * c ^ 2 + s ^ 2) ^ 2) := key2
    _ = (1 + s) * (m * (4 * c ^ 2 + s ^ 2)) ^ 2 := by ring


lemma re_inv_kappa {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c / (c ^ 2 + t ^ 2 / 4) = 2 * π * kappa (2 * c) t := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : c ^ 2 + t ^ 2 / 4 ≠ 0 := by positivity
  have h2 : (2 * c) ^ 2 + t ^ 2 ≠ 0 := by positivity
  unfold kappa
  field_simp
  ring

theorem mass_shift (τ : ℝ) : ∫ t : ℝ, kappa (1 / 2) (τ - t) = 1 := by
  rw [integral_sub_left_eq_self (fun t => kappa (1 / 2) t) volume τ]
  exact integral_kappa (by norm_num)

lemma integrable_shift_mul {a : ℝ} (ha : 0 < a) (τ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ t, |g t| ≤ M) :
    Integrable (fun t : ℝ => kappa a (τ - t) * g t) := by
  have h1 : Integrable (fun t : ℝ => kappa a (τ - t)) :=
    (integrable_kappa ha).comp_sub_left τ
  exact h1.mul_bdd (c := M) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hM t)

theorem conv_re {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ∫ t : ℝ, kappa (1 / 2) (τ - t) * (c / (c ^ 2 + t ^ 2 / 4)) =
      (c + 1 / 4) / ((c + 1 / 4) ^ 2 + τ ^ 2 / 4) := by
  have e : ∀ t : ℝ, kappa (1 / 2) (τ - t) * (c / (c ^ 2 + t ^ 2 / 4)) =
      (2 * π) * (kappa (1 / 2) (τ - t) * kappa (2 * c) t) := by
    intro t; rw [re_inv_kappa hc]; ring
  simp_rw [e]
  rw [integral_const_mul, kappa_conv (by norm_num) (by positivity) τ]
  have h := re_inv_kappa (c := c + 1 / 4) (by positivity) τ
  rw [h]
  congr 2
  ring_nf


lemma term_le_inv (n : ℕ) (t : ℝ) : term n t ≤ 1 / ((n : ℝ) + 1) := by
  unfold term
  have : 0 ≤ ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4) := by positivity
  linarith

lemma continuous_term (n : ℕ) : Continuous (term n) := by
  unfold term
  have h : ∀ t : ℝ, ((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 ≠ 0 := fun t => by positivity
  exact continuous_const.sub (continuous_const.div (by fun_prop) h)

lemma abs_term_le (n : ℕ) (t : ℝ) : |term n t| ≤ 1 / ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (term_nonneg n t)]; exact term_le_inv n t

/-- The `n`-th summand of the Gauss series at `½ + iτ/2`, real part. -/
noncomputable def termHalf (n : ℕ) (τ : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1) - ((n : ℝ) + 3 / 2) / (((n : ℝ) + 3 / 2) ^ 2 + τ ^ 2 / 4)

lemma integral_shift_term (n : ℕ) (τ : ℝ) :
    ∫ t : ℝ, kappa (1 / 2) (τ - t) * term n t = termHalf n τ := by
  have hc : (0 : ℝ) < (n : ℝ) + 5 / 4 := by positivity
  have hk : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t)) :=
    (integrable_kappa (by norm_num)).comp_sub_left τ
  have hconst : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * (1 / ((n : ℝ) + 1))) :=
    hk.mul_const _
  have hcont : Continuous (fun t : ℝ => ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)) := by
    have h : ∀ t : ℝ, ((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 ≠ 0 := fun t => by positivity
    exact continuous_const.div (by fun_prop) h
  have hbd : ∀ t : ℝ, |((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)| ≤ 1 / ((n : ℝ) + 5 / 4) := by
    intro t
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hc]
    nlinarith [sq_nonneg t, hc]
  have hsecond := integrable_shift_mul (a := 1 / 2) (by norm_num) τ hcont hbd
  have e : ∀ t : ℝ, kappa (1 / 2) (τ - t) * term n t =
      kappa (1 / 2) (τ - t) * (1 / ((n : ℝ) + 1)) -
        kappa (1 / 2) (τ - t) * (((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)) := by
    intro t; unfold term; ring
  simp_rw [e]
  rw [integral_sub hconst hsecond, integral_mul_const, mass_shift, conv_re hc τ]
  unfold termHalf
  have : (n : ℝ) + 5 / 4 + 1 / 4 = (n : ℝ) + 3 / 2 := by ring
  rw [this]; ring

lemma integrable_shift_term (n : ℕ) (τ : ℝ) :
    Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * term n t) :=
  integrable_shift_mul (by norm_num) τ (continuous_term n) (abs_term_le n)

lemma termHalf_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ termHalf n τ := by
  rw [← integral_shift_term]
  exact integral_nonneg fun t => mul_nonneg (kappa_pos (by norm_num) _).le (term_nonneg n t)

lemma termHalf_le (n : ℕ) (τ : ℝ) :
    termHalf n τ ≤ (1 / 2 + τ ^ 2 / 4) / ((n : ℝ) + 1) ^ 2 := by
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  set q : ℝ := τ ^ 2 / 4 with hq
  have hq0 : 0 ≤ q := by positivity
  have hc' : (n : ℝ) + 3 / 2 = m + 1 / 2 := by rw [hm]; ring
  unfold termHalf
  rw [hc', ← hm]
  set c : ℝ := m + 1 / 2 with hcd
  have hmc : m ≤ c := by rw [hcd]; linarith
  have hc1 : 1 ≤ c := by linarith
  have hpos : 0 < c ^ 2 + q := by positivity
  have e : 1 / m - c / (c ^ 2 + q) = (c / 2 + q) / (m * (c ^ 2 + q)) := by
    have : c / 2 + q = c ^ 2 + q - m * c := by rw [hcd]; ring
    rw [this]; field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : c * m ^ 2 ≤ m * c ^ 2 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (sub_nonneg.2 hmc)]
  have h2 : q * m ^ 2 ≤ q * (m * c ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hq0
    nlinarith
  nlinarith [mul_nonneg hq0 (by positivity : (0:ℝ) ≤ m * (c ^ 2 + q)), mul_nonneg hq0 (by positivity : (0:ℝ) ≤ m * q)]

lemma summable_inv_sq_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

lemma summable_termHalf (τ : ℝ) : Summable (fun n => termHalf n τ) := by
  refine Summable.of_nonneg_of_le (fun n => termHalf_nonneg n τ) (fun n => termHalf_le n τ) ?_
  have := summable_inv_sq_succ.mul_left (1 / 2 + τ ^ 2 / 4)
  refine this.congr fun n => ?_
  ring

lemma summable_term (t : ℝ) : Summable (fun n => term n t) := by
  refine Summable.of_nonneg_of_le (fun n => term_nonneg n t) (fun n => term_le n t) ?_
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1:ℝ) < 3 / 2))
  have := h.mul_left ((1 + |t|) ^ (1 / 2 : ℝ))
  refine this.congr fun n => ?_
  push_cast
  ring


/-- Real part of the Gauss series at `x + iy`, `x > 0`. -/
theorem re_digamma_series {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (Complex.digamma (⟨x, y⟩ : ℂ)).re =
      -Real.eulerMascheroniConstant - x / (x ^ 2 + y ^ 2) +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + x) / (((n : ℝ) + 1 + x) ^ 2 + y ^ 2)) := by
  have hs : ∀ m : ℕ, (⟨x, y⟩ : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hoff : GppDigammaSeries.OffPoles (⟨x, y⟩ : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [← GppDigammaGaussSeries.digammaSeries_eq_digamma hs]
  unfold GppDigammaSeries.digammaSeries
  rw [Complex.add_re, Complex.sub_re, Complex.re_tsum (GppDigammaSeries.summable_digammaSeriesTerm hoff)]
  have hpole : ((⟨x, y⟩ : ℂ)⁻¹).re = x / (x ^ 2 + y ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_mk]
    congr 1; ring
  have hterm : ∀ n : ℕ, (GppDigammaSeries.digammaSeriesTerm (⟨x, y⟩ : ℂ) n).re =
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + x) / (((n : ℝ) + 1 + x) ^ 2 + y ^ 2) := by
    intro n
    unfold GppDigammaSeries.digammaSeriesTerm
    rw [Complex.sub_re]
    have h1 : (((n : ℂ) + 1)⁻¹).re = 1 / ((n : ℝ) + 1) := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    have h2 : (((n : ℂ) + 1 + ⟨x, y⟩)⁻¹).re =
        ((n : ℝ) + 1 + x) / (((n : ℝ) + 1 + x) ^ 2 + y ^ 2) := by
      rw [Complex.inv_re]
      have e1 : ((n : ℂ) + 1 + ⟨x, y⟩).re = (n : ℝ) + 1 + x := by simp
      have e2 : Complex.normSq ((n : ℂ) + 1 + ⟨x, y⟩) = ((n : ℝ) + 1 + x) ^ 2 + y ^ 2 := by
        rw [Complex.normSq_apply, e1]
        have : ((n : ℂ) + 1 + ⟨x, y⟩).im = y := by simp
        rw [this]; ring
      rw [e1, e2]
    rw [h1, h2]
  simp only [hterm, hpole, Complex.neg_re, Complex.ofReal_re]


/-- The shifted summands, `κ_{1/2}(τ − t) · term n t`. -/
noncomputable def shiftTerm (τ : ℝ) (n : ℕ) (t : ℝ) : ℝ := kappa (1 / 2) (τ - t) * term n t

lemma shiftTerm_nonneg (τ : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ shiftTerm τ n t :=
  mul_nonneg (kappa_pos (by norm_num) _).le (term_nonneg n t)

lemma integrable_shiftTerm (τ : ℝ) (n : ℕ) : Integrable (shiftTerm τ n) :=
  integrable_shift_term n τ

lemma integral_shiftTerm (τ : ℝ) (n : ℕ) : ∫ t, shiftTerm τ n t = termHalf n τ :=
  integral_shift_term n τ

lemma summable_shiftTerm (τ t : ℝ) : Summable (fun n => shiftTerm τ n t) :=
  (summable_term t).mul_left _

lemma tsum_shiftTerm (τ t : ℝ) :
    ∑' n, shiftTerm τ n t = kappa (1 / 2) (τ - t) * ∑' n, term n t := by
  unfold shiftTerm; rw [tsum_mul_left]

lemma integrable_tsum_shiftTerm (τ : ℝ) : Integrable (fun t => ∑' n, shiftTerm τ n t) := by
  have hmeas : ∀ n, AEMeasurable (fun t => ‖shiftTerm τ n t‖ₑ) volume := fun n =>
    (integrable_shiftTerm τ n).aemeasurable.enorm
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ n ∈ Finset.range N, shiftTerm τ n t) (fun N => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun n _ => (integrable_shiftTerm τ n).aestronglyMeasurable
    · exact ae_of_all _ fun t => (summable_shiftTerm τ t).hasSum.tendsto_sum_nat
  · unfold HasFiniteIntegral
    calc ∫⁻ t, ‖∑' n, shiftTerm τ n t‖ₑ ≤ ∫⁻ t, ∑' n, ‖shiftTerm τ n t‖ₑ :=
          lintegral_mono fun t => enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ t, ‖shiftTerm τ n t‖ₑ := lintegral_tsum hmeas
      _ = ∑' n, ENNReal.ofReal (termHalf n τ) := by
          congr 1; ext n
          rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_shiftTerm τ n)]
          congr 1
          rw [← integral_shiftTerm]
          exact integral_congr_ae (ae_of_all _ fun t => by
            simp [Real.norm_of_nonneg (shiftTerm_nonneg τ n t)])
      _ = ENNReal.ofReal (∑' n, termHalf n τ) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => termHalf_nonneg n τ) (summable_termHalf τ)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

lemma integral_tsum_shiftTerm (τ : ℝ) :
    ∫ t, ∑' n, shiftTerm τ n t = ∑' n, termHalf n τ := by
  have h := integral_tsum_of_summable_integral_norm (μ := volume) (F := shiftTerm τ)
    (integrable_shiftTerm τ) (by
      refine (summable_termHalf τ).congr fun n => ?_
      rw [← integral_shiftTerm]
      exact (integral_congr_ae (ae_of_all _ fun t => by
        simp [Real.norm_of_nonneg (shiftTerm_nonneg τ n t)])).symm)
  rw [← h]
  exact tsum_congr fun n => integral_shiftTerm τ n


lemma kappa_half (x : ℝ) : kappa (1 / 2) x = (1 / (2 * π)) / (1 / 4 + x ^ 2) := by
  unfold kappa
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h : (1 / 4 + x ^ 2) ≠ 0 := by positivity
  have h' : ((1 / 2 : ℝ) ^ 2 + x ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma re_digamma_zq (t : ℝ) :
    (Complex.digamma (zq t)).re =
      -Real.eulerMascheroniConstant - (1 / 4) / ((1 / 4) ^ 2 + t ^ 2 / 4) + ∑' n, term n t := by
  rw [zq_eq, re_digamma_series (by norm_num) (t / 2)]
  have e1 : (1 / 4 : ℝ) / ((1 / 4) ^ 2 + (t / 2) ^ 2) = (1 / 4) / ((1 / 4) ^ 2 + t ^ 2 / 4) := by
    congr 2; ring
  have e2 : ∀ n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (t / 2) ^ 2))
      = term n t := by
    intro n; unfold term; congr 2 <;> ring
  rw [e1]
  congr 1
  exact tsum_congr e2

lemma re_digamma_half (τ : ℝ) :
    (Complex.digamma (⟨1 / 2, τ / 2⟩ : ℂ)).re =
      -Real.eulerMascheroniConstant - (1 / 2) / ((1 / 2) ^ 2 + τ ^ 2 / 4) + ∑' n, termHalf n τ := by
  rw [re_digamma_series (by norm_num) (τ / 2)]
  have e1 : (1 / 2 : ℝ) / ((1 / 2) ^ 2 + (τ / 2) ^ 2) = (1 / 2) / ((1 / 2) ^ 2 + τ ^ 2 / 4) := by
    congr 2; ring
  have e2 : ∀ n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 2) / (((n : ℝ) + 1 + 1 / 2) ^ 2 + (τ / 2) ^ 2))
      = termHalf n τ := by
    intro n; unfold termHalf; congr 2 <;> ring
  rw [e1]
  congr 1
  exact tsum_congr e2

lemma integrable_shift_pole (τ : ℝ) :
    Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * ((1 / 4) / ((1 / 4) ^ 2 + t ^ 2 / 4))) := by
  have hcont : Continuous (fun t : ℝ => (1 / 4 : ℝ) / ((1 / 4) ^ 2 + t ^ 2 / 4)) := by
    have h : ∀ t : ℝ, (1 / 4 : ℝ) ^ 2 + t ^ 2 / 4 ≠ 0 := fun t => by positivity
    exact continuous_const.div (by fun_prop) h
  have hbd : ∀ t : ℝ, |(1 / 4 : ℝ) / ((1 / 4) ^ 2 + t ^ 2 / 4)| ≤ 4 := by
    intro t
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  exact integrable_shift_mul (by norm_num) τ hcont hbd

lemma integrable_shift_re_digamma (τ : ℝ) :
    Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * (Complex.digamma (zq t)).re) := by
  have hk : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t)) :=
    (integrable_kappa (by norm_num)).comp_sub_left τ
  have hS : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * ∑' n, term n t) := by
    have := integrable_tsum_shiftTerm τ
    refine this.congr (ae_of_all _ fun t => ?_)
    exact tsum_shiftTerm τ t
  have h := ((hk.mul_const (-Real.eulerMascheroniConstant)).sub (integrable_shift_pole τ)).add hS
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [re_digamma_zq]; ring

/-- **The archimedean half of `e_corr`.**  Convolving `Re ψ(¼ + it/2)` with the Cauchy kernel
`κ_{1/2}(x) = (1/2π)/(¼ + x²)` moves the real part from `¼` to `½`:
`∫ κ_{1/2}(τ − t) · Re ψ(¼ + it/2) dt = Re ψ(½ + iτ/2)`. -/
theorem conv_re_digamma (τ : ℝ) :
    ∫ t : ℝ, kappa (1 / 2) (τ - t) * (Complex.digamma (zq t)).re =
      (Complex.digamma (⟨1 / 2, τ / 2⟩ : ℂ)).re := by
  have hk : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t)) :=
    (integrable_kappa (by norm_num)).comp_sub_left τ
  have hS : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * ∑' n, term n t) := by
    have := integrable_tsum_shiftTerm τ
    refine this.congr (ae_of_all _ fun t => ?_)
    exact tsum_shiftTerm τ t
  have e : ∀ t : ℝ, kappa (1 / 2) (τ - t) * (Complex.digamma (zq t)).re =
      (kappa (1 / 2) (τ - t) * (-Real.eulerMascheroniConstant) -
        kappa (1 / 2) (τ - t) * ((1 / 4) / ((1 / 4) ^ 2 + t ^ 2 / 4))) +
        kappa (1 / 2) (τ - t) * ∑' n, term n t := by
    intro t; rw [re_digamma_zq]; ring
  have hA : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * (-Real.eulerMascheroniConstant)) :=
    hk.mul_const _
  have hsub : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t) * (-Real.eulerMascheroniConstant) -
      kappa (1 / 2) (τ - t) * ((1 / 4) / ((1 / 4) ^ 2 + t ^ 2 / 4))) :=
    hA.sub (integrable_shift_pole τ)
  simp_rw [e]
  rw [integral_add hsub hS, integral_sub hA (integrable_shift_pole τ), integral_mul_const, mass_shift,
    conv_re (by norm_num : (0 : ℝ) < 1 / 4) τ, re_digamma_half]
  have hS' : ∫ t : ℝ, kappa (1 / 2) (τ - t) * ∑' n, term n t = ∑' n, termHalf n τ := by
    rw [← integral_tsum_shiftTerm]
    exact integral_congr_ae (ae_of_all _ fun t => (tsum_shiftTerm τ t).symm)
  rw [hS']
  have : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
  rw [this]; ring

/-- The same identity for the pairing weight `ρ̄ = Re ψ(¼ + it/2) − log π`:
`P * ρ̄ = Re ψ(½ + iτ/2) − log π`, with `P = κ_{1/2}`. -/
theorem conv_rhoBar (τ : ℝ) :
    ∫ t : ℝ, kappa (1 / 2) (τ - t) * rhoBar t =
      (Complex.digamma (⟨1 / 2, τ / 2⟩ : ℂ)).re - Real.log Real.pi := by
  have hk : Integrable (fun t : ℝ => kappa (1 / 2) (τ - t)) :=
    (integrable_kappa (by norm_num)).comp_sub_left τ
  have e : ∀ t : ℝ, kappa (1 / 2) (τ - t) * rhoBar t =
      kappa (1 / 2) (τ - t) * (Complex.digamma (zq t)).re - kappa (1 / 2) (τ - t) * Real.log Real.pi := by
    intro t; unfold rhoBar; ring
  simp_rw [e]
  rw [integral_sub (integrable_shift_re_digamma τ) (hk.mul_const _), integral_mul_const, mass_shift,
    conv_re_digamma]
  ring

end GppDigammaCauchy

#print axioms GppDigammaCauchy.term_le
#print axioms GppDigammaCauchy.integrable_tsum_shiftTerm
#print axioms GppDigammaCauchy.conv_re_digamma
#print axioms GppDigammaCauchy.conv_rhoBar
