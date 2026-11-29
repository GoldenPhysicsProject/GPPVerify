/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Heart of the Cosmos / Grok,
GPT/D2, audited by Touchstone and Turbo)
-/
import GppVerify.RiemannHypothesis.MellinTwistContact
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity
import GppVerify.RiemannHypothesis.DigammaQuarterValue

/-!
# The balanced Mellin twist of the fully completed Weil form

For `0 ≤ θ < 1/2` and test functions `f₁, f₂` that are `C²` and supported in `I = [−L/2, L/2]`,
with `A = ½ (A_{f₁f₂} + A_{f₂f₁})` the symmetrised cross-correlation (`A_{fg}(t) = ∫ f(x) g(x+t) dx`),

  `W_θ(f₁, f₂) = C_{∞,θ} A(0) + 2∫₀^∞ w(t) cosh(θt) [A(0) − A(t)] dt
                  + 2∫_ℝ A(t) cosh(t/2) cosh(θt) dt − 2 Σ_{n≥2} Λ(n) n^{−1/2} cosh(θ log n) A(log n)`,

`w(t) = e^{−t/2}/(1 − e^{−2t})`, `C_{∞,θ} = ½[ψ(1/4 + θ/2) + ψ(1/4 − θ/2)] − log π`, `W_θ(f) := W_θ(f, f)`.
This file defines it (`Wθ`, through the functional `Phi` of the correlation function) and proves:

* **bilinearity and symmetry** (`Wθ_add_left`, `Wθ_smul_left`, `Wθ_add_right`, `Wθ_smul_right`,
  `Wθ_comm`), with the integrability the definition needs supplied by `integrableOn_arch`
  (`θ < 1/2` is exactly the convergence hypothesis at infinity; the `C²` hypothesis gives
  `A(0) − A(t) = O(t)` at `0`);
* **the twist identity**: `W_θ(f) = W_0(e^{θx} f, e^{−θx} f)` (`Wθ_twist`) and
  `W_0(e^{θx} f, e^{−θx} f) = W_0(cosh(θx) f) − W_0(sinh(θx) f)` (`Wζ_twist_cosh_sinh`), the
  scalar contact identity `C_{∞,θ} − C_{∞,0} = −2∫₀^∞ w(t)(cosh θt − 1) dt` (from
  `MellinTwistContact`) being the only non-algebraic step (`Phi_twist`);
* **`W_0` is the in-tree Weil form**: `W_0(f, f) = GppArithmeticReflection.weilForm (autocorr f)`
  (`Wθ_zero_eq_weilForm`).

## What the twist does not do

It is an identity between forms. It does **not** transport positivity: the twisted form `W_θ` need
not be nonnegative when `W_0` is, as the filed 2×2 example shows (`r = 0.9`, `θ = 1/4`, where
`0.9 · cosh(1/2) = 1.0149 > 1`). Nothing here asserts positivity of `W_θ` or of `W_0`, and no zero of
`ζ` is used.
-/

open Set MeasureTheory

noncomputable section

namespace GppMellinTwist

theorem w_pos {t : ℝ} (ht : 0 < t) : 0 < w t := by
  unfold w
  have : 0 < 1 - Real.exp (-2 * t) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -2 * t < 0)
    linarith
  positivity

/-- `w(t) ≤ e^{−t/2} (1 + 2t) / (2t)` for `t > 0`. -/
theorem w_le {t : ℝ} (ht : 0 < t) : w t ≤ Real.exp (-t / 2) * ((1 + 2 * t) / (2 * t)) := by
  have hpos : 0 < 1 - Real.exp (-2 * t) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -2 * t < 0)
    linarith
  have h1 : 2 * t / (1 + 2 * t) ≤ 1 - Real.exp (-2 * t) := by
    have hge : 2 * t + 1 ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t); linarith
    have hexp : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp]
    have hp : 0 < Real.exp (2 * t) := Real.exp_pos _
    have : (Real.exp (2 * t))⁻¹ ≤ 1 / (1 + 2 * t) := by
      rw [one_div]; apply inv_anti₀ (by linarith) (by linarith)
    calc 2 * t / (1 + 2 * t) = 1 - 1 / (1 + 2 * t) := by field_simp; ring
      _ ≤ 1 - (Real.exp (2 * t))⁻¹ := by linarith
  unfold w
  rw [div_le_iff₀ hpos]
  have hE : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hfac : 1 ≤ (1 + 2 * t) / (2 * t) * (1 - Real.exp (-2 * t)) := by
    calc (1 : ℝ) = (1 + 2 * t) / (2 * t) * (2 * t / (1 + 2 * t)) := by field_simp
      _ ≤ (1 + 2 * t) / (2 * t) * (1 - Real.exp (-2 * t)) := by
        apply mul_le_mul_of_nonneg_left h1; positivity
  calc Real.exp (-t / 2) = Real.exp (-t / 2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-t / 2) * ((1 + 2 * t) / (2 * t) * (1 - Real.exp (-2 * t))) :=
        mul_le_mul_of_nonneg_left hfac hE.le
    _ = _ := by ring

theorem cosh_le_exp {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  linarith

theorem measurable_w : Measurable w := by
  unfold w; fun_prop

/-- **Integrability of the archimedean integrand.** For a continuous globally Lipschitz `A` and
`0 ≤ θ < 1/2`, `t ↦ w(t) cosh(θt) (A(0) − A(t))` is integrable on `(0, ∞)`. -/
theorem integrableOn_arch {A : ℝ → ℝ} (hA : Continuous A) {K : ℝ}
    (hK : ∀ t, |A 0 - A t| ≤ K * |t|) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    IntegrableOn (fun t => w t * Real.cosh (θ * t) * (A 0 - A t)) (Ioi 0) := by
  have hK0 : 0 ≤ K := by
    have := hK 1
    simp at this
    linarith [abs_nonneg (A 0 - A 1)]
  have hc : 0 < 1 / 2 - θ := by linarith
  have hdom : IntegrableOn (fun t : ℝ => K / 2 * (Real.exp (-(1 / 2 - θ) * t) +
      2 * (t * Real.exp (-(1 / 2 - θ) * t)))) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 - θ) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    exact (h1.add ((GppDigammaIntegral.integrableOn_t_exp hc).const_mul 2)).const_mul (K / 2)
  refine Integrable.mono' hdom ?_ ?_
  · have : Measurable fun t => w t * Real.cosh (θ * t) * (A 0 - A t) := by
      have := measurable_w
      have hA' := hA.measurable
      fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (w_pos ht'),
      abs_of_pos (Real.cosh_pos _)]
    have hw := w_le ht'
    have hch : Real.cosh (θ * t) ≤ Real.exp (θ * t) := cosh_le_exp (by positivity)
    have hA1 : |A 0 - A t| ≤ K * t := by simpa [abs_of_pos ht'] using hK t
    have hexp : Real.exp (-t / 2) * Real.exp (θ * t) = Real.exp (-(1 / 2 - θ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc w t * Real.cosh (θ * t) * |A 0 - A t|
        ≤ (Real.exp (-t / 2) * ((1 + 2 * t) / (2 * t))) * Real.exp (θ * t) * (K * t) := by
          gcongr
      _ = K / 2 * ((1 + 2 * t) * (Real.exp (-t / 2) * Real.exp (θ * t))) := by
          field_simp
      _ = K / 2 * (Real.exp (-(1 / 2 - θ) * t) + 2 * (t * Real.exp (-(1 / 2 - θ) * t))) := by
          rw [hexp]; ring

/-! ## The twisted Weil functional on a correlation function -/

/-- The prime-side sum of the twisted form: `Σ_n Λ(n) n^{-1/2} cosh(θ log n) A(log n)`. The terms
at `n = 0, 1` vanish because `Λ(0) = Λ(1) = 0`, so this is the sum over `n ≥ 2`. -/
def primeTerm (θ : ℝ) (A : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cosh (θ * Real.log n) *
    A (Real.log n)

/-- The twisted Weil functional of a correlation function `A`:
`C_{∞,θ} A(0) + 2∫₀^∞ w(t) cosh(θt)[A(0) − A(t)] dt + 2∫_ℝ A(t) cosh(t/2) cosh(θt) dt
  − 2 Σ_{n ≥ 2} Λ(n) n^{-1/2} cosh(θ log n) A(log n)`. -/
def Phi (θ : ℝ) (A : ℝ → ℝ) : ℝ :=
  cInf θ * A 0 + 2 * (∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (A 0 - A t))
    + 2 * (∫ t : ℝ, A t * Real.cosh (t / 2) * Real.cosh (θ * t)) - 2 * primeTerm θ A

/-- The class of correlation functions on which `Phi` is defined and linear: continuous,
compactly supported, and Lipschitz at `0` (`|A 0 − A t| ≤ K |t|`). -/
structure GoodA (A : ℝ → ℝ) : Prop where
  cont : Continuous A
  compact : HasCompactSupport A
  lip : ∃ K : ℝ, ∀ t, |A 0 - A t| ≤ K * |t|

theorem GoodA.add {A B : ℝ → ℝ} (hA : GoodA A) (hB : GoodA B) : GoodA (fun t => A t + B t) := by
  refine ⟨hA.cont.add hB.cont, hA.compact.add hB.compact, ?_⟩
  obtain ⟨K1, h1⟩ := hA.lip
  obtain ⟨K2, h2⟩ := hB.lip
  refine ⟨K1 + K2, fun t => ?_⟩
  calc |(A 0 + B 0) - (A t + B t)| = |(A 0 - A t) + (B 0 - B t)| := by ring_nf
    _ ≤ |A 0 - A t| + |B 0 - B t| := abs_add_le _ _
    _ ≤ K1 * |t| + K2 * |t| := add_le_add (h1 t) (h2 t)
    _ = (K1 + K2) * |t| := by ring

theorem GoodA.smul {A : ℝ → ℝ} (hA : GoodA A) (c : ℝ) : GoodA (fun t => c * A t) := by
  refine ⟨continuous_const.mul hA.cont, hA.compact.mul_left, ?_⟩
  obtain ⟨K, h⟩ := hA.lip
  refine ⟨|c| * K, fun t => ?_⟩
  calc |c * A 0 - c * A t| = |c| * |A 0 - A t| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (K * |t|) := mul_le_mul_of_nonneg_left (h t) (abs_nonneg c)
    _ = |c| * K * |t| := by ring

theorem summable_prime {A : ℝ → ℝ} (hA : HasCompactSupport A) (c : ℕ → ℝ) :
    Summable (fun n : ℕ => c n * A (Real.log n)) := by
  obtain ⟨R, hR⟩ := hA.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine summable_of_hasFiniteSupport ?_
  refine (Set.finite_Iic ⌈Real.exp R⌉₊).subset ?_
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  have hAn : A (Real.log n) ≠ 0 := fun h => hn (by simp [h])
  have hmem : Real.log n ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ hAn)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hlog : Real.log n ≤ R := (le_abs_self _).trans hmem
  by_cases hn0 : n = 0
  · subst hn0; exact Set.mem_Iic.2 (Nat.zero_le _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have : (n : ℝ) ≤ Real.exp R := by
    rw [← Real.exp_log hnpos]; exact Real.exp_le_exp.2 hlog
  exact Set.mem_Iic.2 (Nat.le_ceil _ |> fun h => (Nat.cast_le.1 (this.trans h)))

theorem integrable_pole {A : ℝ → ℝ} (hA : GoodA A) (θ : ℝ) :
    Integrable (fun t : ℝ => A t * Real.cosh (t / 2) * Real.cosh (θ * t)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · have := hA.cont; fun_prop
  · have h1 : HasCompactSupport (fun t : ℝ => A t * Real.cosh (t / 2)) :=
      hA.compact.mul_right
    exact h1.mul_right

theorem integrableOn_arch_good {A : ℝ → ℝ} (hA : GoodA A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    IntegrableOn (fun t => w t * Real.cosh (θ * t) * (A 0 - A t)) (Ioi 0) := by
  obtain ⟨K, hK⟩ := hA.lip
  exact integrableOn_arch hA.cont hK hθ0 hθ

theorem primeTerm_add {θ : ℝ} {A B : ℝ → ℝ} (hA : GoodA A) (hB : GoodA B) :
    primeTerm θ (fun t => A t + B t) = primeTerm θ A + primeTerm θ B := by
  unfold primeTerm
  rw [← Summable.tsum_add (summable_prime hA.compact _) (summable_prime hB.compact _)]
  congr 1; funext n; ring

theorem primeTerm_smul {θ : ℝ} {A : ℝ → ℝ} (c : ℝ) :
    primeTerm θ (fun t => c * A t) = c * primeTerm θ A := by
  unfold primeTerm
  rw [← tsum_mul_left]
  congr 1; funext n; ring

theorem Phi_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) {A B : ℝ → ℝ} (hA : GoodA A)
    (hB : GoodA B) : Phi θ (fun t => A t + B t) = Phi θ A + Phi θ B := by
  unfold Phi
  beta_reduce
  have e1 : ∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * ((A 0 + B 0) - (A t + B t)) =
      (∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (A 0 - A t)) +
        ∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (B 0 - B t) := by
    rw [← integral_add (integrableOn_arch_good hA hθ0 hθ) (integrableOn_arch_good hB hθ0 hθ)]
    congr 1; funext t; ring
  have e2 : ∫ t : ℝ, (A t + B t) * Real.cosh (t / 2) * Real.cosh (θ * t) =
      (∫ t : ℝ, A t * Real.cosh (t / 2) * Real.cosh (θ * t)) +
        ∫ t : ℝ, B t * Real.cosh (t / 2) * Real.cosh (θ * t) := by
    rw [← integral_add (integrable_pole hA θ) (integrable_pole hB θ)]
    congr 1; funext t; ring
  rw [primeTerm_add hA hB, e1, e2]
  ring

theorem Phi_smul {θ : ℝ} (c : ℝ) {A : ℝ → ℝ} :
    Phi θ (fun t => c * A t) = c * Phi θ A := by
  unfold Phi
  beta_reduce
  have e1 : ∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (c * A 0 - c * A t) =
      c * ∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (A 0 - A t) := by
    rw [← integral_const_mul]
    congr 1; funext t; ring
  have e2 : ∫ t : ℝ, c * A t * Real.cosh (t / 2) * Real.cosh (θ * t) =
      c * ∫ t : ℝ, A t * Real.cosh (t / 2) * Real.cosh (θ * t) := by
    rw [← integral_const_mul]
    congr 1; funext t; ring
  rw [primeTerm_smul, e1, e2]
  ring

/-! ## Cross-correlation and the twisted Weil form of a pair -/

/-- The cross-correlation `A_{fg}(t) = ∫ f(x) g(x + t) dx`. -/
def cross (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, f x * g (x + t)

/-- The symmetrised cross-correlation `½ (A_{fg} + A_{gf})`. -/
def asym (f g : ℝ → ℝ) (t : ℝ) : ℝ := (cross f g t + cross g f t) / 2

/-- The twisted Weil form `W_θ(f, g) = Phi_θ (symmetrised cross-correlation of f, g)`; `W_θ(f) := W_θ(f, f)`. -/
def Wθ (θ : ℝ) (f g : ℝ → ℝ) : ℝ := Phi θ (asym f g)

theorem asym_comm (f g : ℝ → ℝ) : asym f g = asym g f := by
  funext t; unfold asym; ring

theorem Wθ_comm (θ : ℝ) (f g : ℝ → ℝ) : Wθ θ f g = Wθ θ g f := by
  unfold Wθ; rw [asym_comm]

/-- Test functions: `C²`, supported in `I = [−L/2, L/2]`. -/
structure Adm (L : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  supp : ∀ x, L / 2 < |x| → f x = 0

theorem Adm.compact {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) ?_
  intro x hx
  apply hf.supp
  by_contra h
  rw [not_lt, abs_le] at h
  exact hx ⟨h.1, h.2⟩

theorem Adm.continuous {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) : Continuous f := hf.smooth.continuous

theorem Adm.add {L : ℝ} {f g : ℝ → ℝ} (hf : Adm L f) (hg : Adm L g) : Adm L (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, fun x hx => by simp [hf.supp x hx, hg.supp x hx]⟩

theorem Adm.smul {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) (c : ℝ) : Adm L (fun x => c * f x) :=
  ⟨contDiff_const.mul hf.smooth, fun x hx => by simp [hf.supp x hx]⟩

theorem integrable_cross_integrand {f g : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (t : ℝ) : Integrable (fun x : ℝ => f x * g (x + t)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact hf.mul (hg.comp (continuous_id.add continuous_const))
  · exact hfc.mul_right

theorem cross_diff_le {f g : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) {Lg : NNReal} (hL : LipschitzWith Lg g) (t s : ℝ) :
    |cross f g t - cross f g s| ≤ (∫ x : ℝ, |f x|) * (Lg * |t - s|) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  unfold cross
  rw [← integral_sub (integrable_cross_integrand hf hfc hg t) (integrable_cross_integrand hf hfc hg s)]
  rw [← Real.norm_eq_abs]
  calc ‖∫ x : ℝ, (f x * g (x + t) - f x * g (x + s))‖
      ≤ ∫ x : ℝ, |f x| * (Lg * |t - s|) := by
        refine norm_integral_le_of_norm_le (hfi.abs.mul_const _) (Filter.Eventually.of_forall ?_)
        intro x
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        gcongr
        have := hL.dist_le_mul (x + t) (x + s)
        rw [Real.dist_eq, Real.dist_eq] at this
        simpa [add_sub_add_left_eq_sub] using this
    _ = (∫ x : ℝ, |f x|) * (Lg * |t - s|) := integral_mul_const _ _

theorem cross_support {L : ℝ} {f g : ℝ → ℝ} (hf : Adm L f) (hg : Adm L g) (t : ℝ) (ht : L < |t|) :
    cross f g t = 0 := by
  unfold cross
  have : ∀ x : ℝ, f x * g (x + t) = 0 := by
    intro x
    by_cases hx : L / 2 < |x|
    · rw [hf.supp x hx, zero_mul]
    · rw [not_lt] at hx
      have : L / 2 < |x + t| := by
        have h1 : |t| ≤ |x + t| + |x| := by
          calc |t| = |(x + t) - x| := by ring_nf
            _ ≤ |x + t| + |x| := abs_sub _ _
        linarith
      rw [hg.supp _ this, mul_zero]
  simp [this]

theorem lipschitz_cross {L : ℝ} {f g : ℝ → ℝ} (hf : Adm L f) (hg : Adm L g) :
    ∃ K : NNReal, LipschitzWith K (cross f g) := by
  obtain ⟨Lg, hLg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hg.compact hg.smooth
    (by norm_num)
  refine ⟨(∫ x : ℝ, |f x|).toNNReal * Lg, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have := cross_diff_le hf.continuous hf.compact hg.continuous hLg t s
  have hc : (((∫ x : ℝ, |f x|).toNNReal : NNReal) : ℝ) = ∫ x : ℝ, |f x| :=
    Real.coe_toNNReal _ (integral_nonneg fun x => abs_nonneg _)
  simpa [mul_assoc, NNReal.coe_mul, hc] using this

theorem GoodA_asym {L : ℝ} {f g : ℝ → ℝ} (hf : Adm L f) (hg : Adm L g) : GoodA (asym f g) := by
  obtain ⟨K1, h1⟩ := lipschitz_cross hf hg
  obtain ⟨K2, h2⟩ := lipschitz_cross hg hf
  refine ⟨?_, ?_, ?_⟩
  · unfold asym
    exact (h1.continuous.add h2.continuous).div_const 2
  · refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) ?_
    intro t ht
    have hL : L < |t| := by
      by_contra h
      rw [not_lt, abs_le] at h
      exact ht ⟨h.1, h.2⟩
    unfold asym
    rw [cross_support hf hg t hL, cross_support hg hf t hL]
    simp
  · refine ⟨((K1 : ℝ) + K2) / 2, fun t => ?_⟩
    have e1 := h1.dist_le_mul 0 t
    have e2 := h2.dist_le_mul 0 t
    rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg] at e1 e2
    unfold asym
    calc |(cross f g 0 + cross g f 0) / 2 - (cross f g t + cross g f t) / 2|
        = |((cross f g 0 - cross f g t) + (cross g f 0 - cross g f t)) / 2| := by ring_nf
      _ ≤ (|cross f g 0 - cross f g t| + |cross g f 0 - cross g f t|) / 2 := by
          rw [abs_div, abs_two]
          gcongr
          exact abs_add_le _ _
      _ ≤ ((K1 : ℝ) * |t| + K2 * |t|) / 2 := by
          gcongr
      _ = ((K1 : ℝ) + K2) / 2 * |t| := by ring

/-! ## Bilinearity -/

theorem cross_add_left {L : ℝ} {f f' g : ℝ → ℝ} (hf : Adm L f) (hf' : Adm L f') (hg : Adm L g)
    (t : ℝ) : cross (fun x => f x + f' x) g t = cross f g t + cross f' g t := by
  unfold cross
  rw [← integral_add (integrable_cross_integrand hf.continuous hf.compact hg.continuous t)
    (integrable_cross_integrand hf'.continuous hf'.compact hg.continuous t)]
  congr 1; funext x; ring

theorem cross_add_right {L : ℝ} {f g g' : ℝ → ℝ} (hf : Adm L f) (hg : Adm L g) (hg' : Adm L g')
    (t : ℝ) : cross f (fun x => g x + g' x) t = cross f g t + cross f g' t := by
  unfold cross
  rw [← integral_add (integrable_cross_integrand hf.continuous hf.compact hg.continuous t)
    (integrable_cross_integrand hf.continuous hf.compact hg'.continuous t)]
  congr 1; funext x; ring

theorem cross_smul_left (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    cross (fun x => c * f x) g t = c * cross f g t := by
  unfold cross
  rw [← integral_const_mul]
  congr 1; funext x; ring

theorem cross_smul_right (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    cross f (fun x => c * g x) t = c * cross f g t := by
  unfold cross
  rw [← integral_const_mul]
  congr 1; funext x; ring

theorem asym_add_left {L : ℝ} {f f' g : ℝ → ℝ} (hf : Adm L f) (hf' : Adm L f') (hg : Adm L g) :
    asym (fun x => f x + f' x) g = fun t => asym f g t + asym f' g t := by
  funext t
  unfold asym
  rw [cross_add_left hf hf' hg, cross_add_right hg hf hf']
  ring

theorem asym_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    asym (fun x => c * f x) g = fun t => c * asym f g t := by
  funext t
  unfold asym
  rw [cross_smul_left, cross_smul_right]
  ring

/-- **Bilinearity of `W_θ`** (additivity in the first argument), for `0 ≤ θ < 1/2` and test
functions `C²`, supported in `I`. -/
theorem Wθ_add_left {θ L : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) {f f' g : ℝ → ℝ} (hf : Adm L f)
    (hf' : Adm L f') (hg : Adm L g) :
    Wθ θ (fun x => f x + f' x) g = Wθ θ f g + Wθ θ f' g := by
  unfold Wθ
  rw [asym_add_left hf hf' hg]
  exact Phi_add hθ0 hθ (GoodA_asym hf hg) (GoodA_asym hf' hg)

/-- Homogeneity in the first argument. -/
theorem Wθ_smul_left (θ c : ℝ) (f g : ℝ → ℝ) :
    Wθ θ (fun x => c * f x) g = c * Wθ θ f g := by
  unfold Wθ
  rw [asym_smul_left]
  exact Phi_smul c

theorem Wθ_add_right {θ L : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) {f g g' : ℝ → ℝ} (hf : Adm L f)
    (hg : Adm L g) (hg' : Adm L g') :
    Wθ θ f (fun x => g x + g' x) = Wθ θ f g + Wθ θ f g' := by
  rw [Wθ_comm, Wθ_add_left hθ0 hθ hg hg' hf, Wθ_comm θ g f, Wθ_comm θ g' f]

theorem Wθ_smul_right (θ c : ℝ) (f g : ℝ → ℝ) :
    Wθ θ f (fun x => c * g x) = c * Wθ θ f g := by
  rw [Wθ_comm, Wθ_smul_left, Wθ_comm]

/-! ## The twist -/

/-- **The twist at the level of correlation functions.** For `0 ≤ θ < 1/2`,
`Phi_θ(A) = Phi_0(cosh(θt) · A(t))`. The only analytic inputs are the contact identity and the
integrability of `w (cosh θt − 1)` (the `θ < 1/2` convergence hypothesis). -/
theorem Phi_twist {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) {A : ℝ → ℝ} (hA : GoodA A) :
    Phi θ A = Phi 0 (fun t => Real.cosh (θ * t) * A t) := by
  unfold Phi
  beta_reduce
  have hcont := contact_identity hθ0 hθ
  have hint := integrableOn_w_cosh hθ0 hθ
  have harch := integrableOn_arch_good hA hθ0 hθ
  have hsplit : ∫ t in Ioi (0 : ℝ), w t * Real.cosh (0 * t) *
        (Real.cosh (θ * 0) * A 0 - Real.cosh (θ * t) * A t) =
      (∫ t in Ioi (0 : ℝ), w t * Real.cosh (θ * t) * (A 0 - A t)) -
        A 0 * ∫ t in Ioi (0 : ℝ), w t * (Real.cosh (θ * t) - 1) := by
    rw [← integral_const_mul, ← integral_sub harch (hint.const_mul (A 0))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [zero_mul, Real.cosh_zero, mul_zero, one_mul, mul_one]
    ring
  have hprime : primeTerm 0 (fun t => Real.cosh (θ * t) * A t) = primeTerm θ A := by
    unfold primeTerm
    congr 1; funext n
    simp only [zero_mul, Real.cosh_zero, mul_one]
    ring
  have hpole : ∫ t : ℝ, Real.cosh (θ * t) * A t * Real.cosh (t / 2) * Real.cosh (0 * t) =
      ∫ t : ℝ, A t * Real.cosh (t / 2) * Real.cosh (θ * t) := by
    congr 1; funext t
    simp only [zero_mul, Real.cosh_zero, mul_one]
    ring
  rw [hsplit, hprime, hpole]
  simp only [mul_zero, Real.cosh_zero, one_mul]
  have hc0 : cInf θ = cInf 0 - 2 * ∫ t in Ioi (0 : ℝ), w t * (Real.cosh (θ * t) - 1) := by
    linarith
  rw [hc0]
  ring

theorem asym_twist {f : ℝ → ℝ} (θ t : ℝ) :
    asym (fun x => Real.exp (θ * x) * f x) (fun x => Real.exp (-θ * x) * f x) t =
      Real.cosh (θ * t) * asym f f t := by
  have e1 : cross (fun x => Real.exp (θ * x) * f x) (fun x => Real.exp (-θ * x) * f x) t =
      Real.exp (-θ * t) * cross f f t := by
    unfold cross
    rw [← integral_const_mul]
    congr 1; funext x
    have : Real.exp (θ * x) * Real.exp (-θ * (x + t)) = Real.exp (-θ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (θ * x) * f x * (Real.exp (-θ * (x + t)) * f (x + t))
        = (Real.exp (θ * x) * Real.exp (-θ * (x + t))) * (f x * f (x + t)) := by ring
      _ = _ := by rw [this]
  have e2 : cross (fun x => Real.exp (-θ * x) * f x) (fun x => Real.exp (θ * x) * f x) t =
      Real.exp (θ * t) * cross f f t := by
    unfold cross
    rw [← integral_const_mul]
    congr 1; funext x
    have : Real.exp (-θ * x) * Real.exp (θ * (x + t)) = Real.exp (θ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-θ * x) * f x * (Real.exp (θ * (x + t)) * f (x + t))
        = (Real.exp (-θ * x) * Real.exp (θ * (x + t))) * (f x * f (x + t)) := by ring
      _ = _ := by rw [this]
  unfold asym
  rw [e1, e2, Real.cosh_eq]
  have : Real.exp (-(θ * t)) = Real.exp (-θ * t) := by congr 1; ring
  rw [this]
  ring

/-- **The twist identity** (Heart Claim 1, first equality): for `f` of class `Adm L` and
`0 ≤ θ < 1/2`, `W_θ(f) = W_0(e^{θx} f, e^{−θx} f)`. -/
theorem Wθ_twist {θ L : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) {f : ℝ → ℝ} (hf : Adm L f) :
    Wθ θ f f = Wθ 0 (fun x => Real.exp (θ * x) * f x) (fun x => Real.exp (-θ * x) * f x) := by
  unfold Wθ
  have : asym (fun x => Real.exp (θ * x) * f x) (fun x => Real.exp (-θ * x) * f x) =
      fun t => Real.cosh (θ * t) * asym f f t := funext (asym_twist θ)
  rw [this]
  exact Phi_twist hθ0 hθ (GoodA_asym hf hf)

theorem Adm.cosh_mul {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) (θ : ℝ) :
    Adm L (fun x => Real.cosh (θ * x) * f x) :=
  ⟨(Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).mul hf.smooth,
    fun x hx => by simp [hf.supp x hx]⟩

theorem Adm.sinh_mul {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) (θ : ℝ) :
    Adm L (fun x => Real.sinh (θ * x) * f x) :=
  ⟨(Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).mul hf.smooth,
    fun x hx => by simp [hf.supp x hx]⟩

/-- **The cosh/sinh form** (Heart Claim 1, second equality):
`W_0(e^{θx} f, e^{−θx} f) = W_0(cosh(θx) f) − W_0(sinh(θx) f)`, with `W_0(h) := W_0(h, h)`. -/
theorem Wζ_twist_cosh_sinh {θ L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) :
    Wθ 0 (fun x => Real.exp (θ * x) * f x) (fun x => Real.exp (-θ * x) * f x) =
      Wθ 0 (fun x => Real.cosh (θ * x) * f x) (fun x => Real.cosh (θ * x) * f x) -
        Wθ 0 (fun x => Real.sinh (θ * x) * f x) (fun x => Real.sinh (θ * x) * f x) := by
  have hc := hf.cosh_mul θ
  have hs := hf.sinh_mul θ
  have hs' := hs.smul (-1)
  have e1 : (fun x => Real.exp (θ * x) * f x) =
      fun x => Real.cosh (θ * x) * f x + Real.sinh (θ * x) * f x := by
    funext x; rw [← add_mul, Real.cosh_add_sinh]
  have e2 : (fun x => Real.exp (-θ * x) * f x) =
      fun x => Real.cosh (θ * x) * f x + (-1) * (Real.sinh (θ * x) * f x) := by
    funext x
    have : Real.exp (-θ * x) = Real.cosh (θ * x) - Real.sinh (θ * x) := by
      rw [Real.cosh_sub_sinh]; congr 1; ring
    rw [this]; ring
  rw [e1, e2]
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [Wθ_add_left h0 h1 hc hs (hc.add hs'), Wθ_add_right h0 h1 hc hc hs',
    Wθ_add_right h0 h1 hs hc hs', Wθ_smul_right, Wθ_smul_right, Wθ_comm 0 (fun x => Real.sinh (θ * x) * f x) (fun x => Real.cosh (θ * x) * f x)]
  ring

/-! ## `W_0` is the in-tree Weil form -/

theorem cross_neg (f : ℝ → ℝ) (t : ℝ) : cross f f (-t) = cross f f t := by
  unfold cross
  rw [← integral_add_right_eq_self (fun x : ℝ => f x * f (x + -t)) t]
  congr 1; funext x
  simp only [add_neg_cancel_right]
  ring

theorem asym_self (f : ℝ → ℝ) : asym f f = cross f f := by
  funext t; unfold asym; ring

theorem autocorr_eq_cross (f : ℝ → ℝ) : GppArithmeticReflection.autocorr f = cross f f := by
  funext t
  unfold GppArithmeticReflection.autocorr cross
  rw [← integral_add_right_eq_self (fun y : ℝ => f y * f (y - t)) t]
  congr 1; funext x
  simp only [add_sub_cancel_right]
  ring

theorem cInf_zero : cInf 0 = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2
    - Real.log Real.pi := by
  unfold cInf
  have h : (1 / 4 + (0 : ℝ) / 2) = 1 / 4 := by ring
  have h' : (1 / 4 - (0 : ℝ) / 2) = 1 / 4 := by ring
  rw [h, h']
  rw [GppDigammaQuarter.digamma_quarter_real, Complex.ofReal_re]
  ring

theorem arch_eq {A : ℝ → ℝ} (hA : GoodA A) :
    GppArchimedeanFloor.archimedeanTerm A =
      cInf 0 * A 0 + 2 * (∫ t in Ioi (0 : ℝ), w t * Real.cosh (0 * t) * (A 0 - A t)) := by
  unfold GppArchimedeanFloor.archimedeanTerm
  have hint := integrableOn_arch_good hA (le_refl 0) (by norm_num)
  have hint' : IntegrableOn (fun t => w t * (A 0 - A t)) (Ioi 0) := by
    simpa using hint
  have hsplit : ∀ u ∈ Ioi (0 : ℝ), GppArchimedeanFloor.archimedeanIntegrand A u =
      w u * (A 0 - A u) + A 0 / 2 * GppArchimedeanFloor.constKernel u := by
    intro u hu
    have hu' : 0 < u := hu
    have hne : (1 - Real.exp (-2 * u)) ≠ 0 := by
      have := Real.exp_lt_one_iff.2 (by linarith : -2 * u < 0)
      linarith
    unfold GppArchimedeanFloor.archimedeanIntegrand GppArchimedeanFloor.constKernel w
    have : Real.exp (-u / 2) = Real.exp (-u / 2) := rfl
    field_simp
    ring
  have hI : ∫ u in Ioi (0 : ℝ), GppArchimedeanFloor.archimedeanIntegrand A u =
      (∫ u in Ioi (0 : ℝ), w u * (A 0 - A u)) +
        A 0 / 2 * ∫ u in Ioi (0 : ℝ), GppArchimedeanFloor.constKernel u := by
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add hint' (GppArchimedeanFloor.integrableOn_constKernel.const_mul _),
      integral_const_mul]
  rw [hI, GppArchimedeanFloor.archimedean_constant_integral, cInf_zero]
  have : ∀ t : ℝ, w t * Real.cosh (0 * t) * (A 0 - A t) = w t * (A 0 - A t) := by
    intro t; simp
  simp only [this]
  ring

/-- **`W_0` is the in-tree Weil form.** For `f` of class `Adm L`,
`W_0(f, f) = weilForm (autocorr f)` (pole + archimedean − prime, as assembled in
`GppArithmeticReflection`). -/
theorem Wθ_zero_eq_weilForm {L : ℝ} {f : ℝ → ℝ} (hf : Adm L f) :
    Wθ 0 f f = GppArithmeticReflection.weilForm (GppArithmeticReflection.autocorr f) := by
  have hA : GoodA (cross f f) := by simpa [asym_self] using GoodA_asym hf hf
  unfold Wθ Phi GppArithmeticReflection.weilForm GppArithmeticReflection.poleTerm
  rw [asym_self, autocorr_eq_cross, arch_eq hA]
  have hprime : GppWeilLadder.primeSide (cross f f) = 2 * primeTerm 0 (cross f f) := by
    unfold GppWeilLadder.primeSide primeTerm
    rw [← tsum_mul_left]
    congr 1; funext n
    rw [cross_neg]
    simp only [zero_mul, Real.cosh_zero, mul_one]
    ring
  have hpole : ∫ u : ℝ, cross f f u * (2 * Real.cosh (u / 2)) =
      2 * ∫ t : ℝ, cross f f t * Real.cosh (t / 2) * Real.cosh (0 * t) := by
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [zero_mul, Real.cosh_zero, mul_one]
    ring
  rw [hprime, hpole]
  ring

end GppMellinTwist

#print axioms GppMellinTwist.Wθ_add_left
#print axioms GppMellinTwist.Wθ_smul_left
#print axioms GppMellinTwist.Wθ_add_right
#print axioms GppMellinTwist.Wθ_smul_right
#print axioms GppMellinTwist.Phi_twist
#print axioms GppMellinTwist.Wθ_twist
#print axioms GppMellinTwist.Wζ_twist_cosh_sinh
#print axioms GppMellinTwist.Wθ_zero_eq_weilForm
