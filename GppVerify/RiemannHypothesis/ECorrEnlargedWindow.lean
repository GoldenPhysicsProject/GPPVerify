/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrFinitePacketNoGo
import GppVerify.RiemannHypothesis.RungOneReductionTwo
import Mathlib.Tactic

/-!
# `e_corr` past `log 2`: the enlarged window, the prime-2 term, and why no finite window selects

Every falsifier so far lives in the first window, `L < log 2`, where no prime is visible. This
module enlarges the test class to an arbitrary window scale `L` and asks the exact question: what
changes between `log 2 < L < log 3`, where the prime `2` enters, and does that select?

## The enlarged class

`WindowCoreAt L` is the pole-killed test class supported in `|y| ≤ L / 2` (the pole-killed window
core, with the scale `L` free instead of `L < log 2`). `AnnihilatorAt L u` is vanishing of
`∫ u(r) ‖hline f r‖²` for every `f : WindowCoreAt L`, and `ECorrWeightAt L w` is equality of the
arithmetic zero-sum pairing with the `w`-weighted frequency form for every such `f`.

## What is proved

* `cos_mul_annihilatorAt`: `cos (v r)` annihilates the whole class `WindowCoreAt L` for every lag
  `v > L`. The class sees autocorrelation lags up to `L` and no further.
* `annihilatorAt_mono`, `annihilator_of_annihilatorAt`: enlarging the window only shrinks the
  annihilator; at `L ≥ log 2` the enlarged annihilators sit inside the core annihilators.
* `zeroSum_autocorr_primeTwo` (the prime-2 term, exact): for `f : WindowCoreAt L` with
  `L < log 3` the zero sum of `autocorr f` is `(1/2π) ∫ ‖hline f r‖² (ρ̄(r) - A₂ cos (r log 2)) dr`
  with `A₂ = 2 log 2 / √2`, from the tree's explicit formula and the one-prime truncation.
  `targetTwo = ρ̄ - A₂ cos (· log 2)` is that arithmetic target, with `ρ̄` as the archimedean part.
* `ecorrWeightAt_iff_annihilatorAt`: for `L < log 3`, `ECorrWeightAt L w` holds exactly when
  `w - targetTwo` annihilates `WindowCoreAt L` (under integrability of the `w`-weighted profiles).
* **The falsifier** `exists_ecorrWeightAt_even_continuous_logGrowth_not_ae_targetTwo`: for every
  `L < log 3` the weight `targetTwo + cos (log 3 · r)` satisfies `ECorrWeightAt L`, is even,
  continuous and of logarithmic growth, and is not a.e. equal to `targetTwo`. The surviving mode is
  the prime-3 lag `cos (log 3 · r)`.
* `exists_annihilatorAt_cos_nonzero`: at **every** finite `L` there is a nonzero even continuous
  bounded annihilator `cos ((|L| + 1) r)`. No finite window trivializes the annihilator class.
* `exists_windowCoreAt_autocorr_log2_pos`, `cos_log2_not_annihilatorAt`: for `L > log 2` the class
  contains a pole-killed function with `autocorr f (log 2) > 0` (an explicit three-bump
  combination `b(· + c) + b(· - c) - κ b` with `c = log 2 / 2`, `κ = e^{c/2} + e^{-c/2}`), so the
  prime-2 mode `cos (log 2 · r)` stops being an annihilator the moment the window passes `log 2`.
* `primeTwo_visible_primeThree_hidden`: for `log 2 < L < log 3` the mode `cos (log 2 · r)` is
  visible and `cos (log 3 · r)` is still an annihilator.

## What this settles, and what it does not

Enlarging the window to `log 2 < L < log 3` makes the prime-2 term appear in the target and
removes the lag-`log 2` cosine from the annihilators, but the annihilator class stays nontrivial:
the first surviving mode moves from `cos (log 2 · r)` to every lag above `L`. The route "enlarged
class annihilators are tempered with Fourier transform vanishing where the sewing data forces it,
hence zero by Fourier uniqueness" cannot close at any finite window, because the annihilator
`cos (v r)` has Fourier support `{±v}` outside `(-L, L)`, and a window of scale `L` sees an
annihilator only through `autocorr f` at lags `|v| ≤ L` (`autocorr_eq_integral_cos`). A selector
therefore needs information at all lags, that is, the whole family of windows, not a larger fixed
one.

Mathlib does have tempered distributions with a Fourier transform
(`Mathlib.Analysis.Distribution.TemperedDistribution`); this module does not use them, because the
target they would serve (annihilator elements have Fourier support forced to vanish, hence are zero)
is false at every finite window by the cosine witnesses above.

Scope. The prime-2 term in this module comes from the arithmetic side (explicit formula plus the
one-prime truncation of the prime side). The tree defines no sewing operator from which a weight
could be derived (`SewingOperatorData` carries the weight as a field), so no weight here is derived
from sewing data; `ρ̄` enters as the archimedean part of `targetTwo` and as the comparison target.
The statements concern the annihilator class and the arithmetic target only: they say nothing about
`SelectorData` for `ρ̄` or `targetTwo`, and nothing about the Riemann Hypothesis.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing GppWindowCancellation
  GppWeilCriterion GppXiZeroCounting GppArithmeticReflection GppArchimedeanId GppPinCelestial
  GppECorrOperatorWeight GppECorrWeightUniqueness GppECorrSewingGrowth
  GppECorrFinitePacketNoGo

open scoped ContDiff

noncomputable section

namespace GppECorrEnlargedWindow

/-- **The pole-killed window class at scale `L`**: real test functions supported in `|y| ≤ L/2`
whose two exponential moments vanish. `WindowCore` is the case `L < log 2`. -/
def WindowCoreAt (L : ℝ) : Type :=
  {f : ℝ → ℝ // IsTestFunction f ∧ PoleKilled f ∧ ∀ y : ℝ, L / 2 < |y| → f y = 0}

/-- Perturbations invisible to every profile of the class at scale `L`. -/
def AnnihilatorAt (L : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ f : WindowCoreAt L, ∫ r : ℝ, u r * ‖hline f.1 r‖ ^ 2 = 0

/-- `e_corr` at scale `L` and weight `w`: the arithmetic zero-sum pairing equals the `w`-weighted
frequency form for every function of the class. -/
def ECorrWeightAt (L : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ f : WindowCoreAt L,
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (((1 / (2 * Real.pi)) * ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 : ℝ) : ℂ)

/-- The arithmetic target below `log 3`: `ρ̄(r) - A₂ cos (r log 2)`. -/
def targetTwo (r : ℝ) : ℝ := rhoBar r - GppRungOneReductionTwo.primeTwoCos r

theorem targetTwo_even (r : ℝ) : targetTwo (-r) = targetTwo r := by
  unfold targetTwo GppRungOneReductionTwo.primeTwoCos
  rw [rhoBar_neg, neg_mul, Real.cos_neg]

theorem targetTwo_continuous : Continuous targetTwo := by
  unfold targetTwo GppRungOneReductionTwo.primeTwoCos
  exact continuous_rhoBar.sub (continuous_const.mul (by fun_prop))

theorem targetTwo_log_growth :
    ∃ C : ℝ, ∀ r : ℝ, |targetTwo r| ≤ C + Real.log (2 + |r|) := by
  obtain ⟨C, hC⟩ := rhoBar_log_growth
  refine ⟨C + GppRungOneReductionTwo.primeTwoA, fun r => ?_⟩
  have h1 := hC r
  have h2 : |GppRungOneReductionTwo.primeTwoCos r| ≤ GppRungOneReductionTwo.primeTwoA := by
    unfold GppRungOneReductionTwo.primeTwoCos
    rw [abs_mul, abs_of_nonneg GppRungOneReductionTwo.primeTwoA_nonneg]
    exact mul_le_of_le_one_right GppRungOneReductionTwo.primeTwoA_nonneg
      (Real.abs_cos_le_one _)
  calc |targetTwo r| ≤ |rhoBar r| + |GppRungOneReductionTwo.primeTwoCos r| := abs_sub _ _
    _ ≤ C + GppRungOneReductionTwo.primeTwoA + Real.log (2 + |r|) := by linarith

/-- The enlarged class has no autocorrelation at any lag above its scale. -/
theorem autocorr_at_lag_gt {L v : ℝ} (f : WindowCoreAt L) (hv : L < v) :
    autocorr f.1 v = 0 := by
  obtain ⟨_, _, hsupp⟩ := f.2
  unfold autocorr
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : L / 2 < |y|
  · simp [hsupp y h]
  · have h1 : |y| ≤ L / 2 := not_lt.mp h
    by_cases h' : L / 2 < |y - v|
    · simp [hsupp (y - v) h']
    · have h2 : |y - v| ≤ L / 2 := not_lt.mp h'
      exfalso
      have htri : v ≤ |y| + |y - v| := by
        have h3 : |y - (y - v)| ≤ |y| + |y - v| := abs_sub y (y - v)
        have h4 : y - (y - v) = v := by ring
        rw [h4] at h3
        exact le_trans (le_abs_self v) h3
      linarith

/-- **`cos (v r)` annihilates the whole class at scale `L` for every lag `v > L`.** -/
theorem cos_mul_annihilatorAt {L v : ℝ} (hv : L < v) :
    AnnihilatorAt L (fun r : ℝ => Real.cos (v * r)) := by
  intro f
  have h := autocorr_at_lag_gt f hv
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 v] at h
  have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have h0 := (mul_eq_zero.1 h).resolve_left hpi
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h0
  beta_reduce
  rw [mul_comm v r]
  ring

/-- Enlarging the window only shrinks the annihilator class. -/
theorem annihilatorAt_mono {L L' : ℝ} (h : L ≤ L') {u : ℝ → ℝ}
    (hu : AnnihilatorAt L' u) : AnnihilatorAt L u := by
  intro f
  exact hu ⟨f.1, f.2.1, f.2.2.1, fun y hy => f.2.2.2 y (by linarith)⟩

/-- At scale `L ≥ log 2` the enlarged annihilators are core annihilators. -/
theorem annihilator_of_annihilatorAt {L : ℝ} (hL : Real.log 2 ≤ L) {u : ℝ → ℝ}
    (hu : AnnihilatorAt L u) : Annihilator u := by
  intro f
  obtain ⟨hf, hk, L', hL', hsupp⟩ := f.2
  have := hu ⟨f.1, hf, hk, fun y hy => hsupp y (by linarith)⟩
  exact this

/-- Integrability of a bounded continuous function against a profile of the enlarged class. -/
theorem integrable_bdd_mul_profileAt {L : ℝ} {u : ℝ → ℝ} (hu : Continuous u)
    (hb : ∃ C : ℝ, ∀ r : ℝ, |u r| ≤ C) (f : WindowCoreAt L) :
    Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.bdd_mul (c := C)
    (GppArchimedeanFrequencySplit.integrable_sq f.2.1) hu.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hC r

theorem integrable_rhoBar_profileAt {L : ℝ} (f : WindowCoreAt L) :
    Integrable (fun r : ℝ => rhoBar r * ‖hline f.1 r‖ ^ 2) := by
  have hh := integrable_sq_rhoBar f.2.1
  refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
  ring

theorem integrable_primeTwoCos_profileAt {L : ℝ} (f : WindowCoreAt L) :
    Integrable (fun r : ℝ => GppRungOneReductionTwo.primeTwoCos r * ‖hline f.1 r‖ ^ 2) := by
  refine integrable_bdd_mul_profileAt ?_ ⟨GppRungOneReductionTwo.primeTwoA, fun r => ?_⟩ f
  · unfold GppRungOneReductionTwo.primeTwoCos
    exact continuous_const.mul (by fun_prop)
  · unfold GppRungOneReductionTwo.primeTwoCos
    rw [abs_mul, abs_of_nonneg GppRungOneReductionTwo.primeTwoA_nonneg]
    exact mul_le_of_le_one_right GppRungOneReductionTwo.primeTwoA_nonneg
      (Real.abs_cos_le_one _)

theorem integrable_targetTwo_profileAt {L : ℝ} (f : WindowCoreAt L) :
    Integrable (fun r : ℝ => targetTwo r * ‖hline f.1 r‖ ^ 2) := by
  have h := (integrable_rhoBar_profileAt f).sub (integrable_primeTwoCos_profileAt f)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Pi.sub_apply, targetTwo]
  ring

/-- **The prime-2 term, exact.** For `f` in the class at scale `L < log 3` the zero sum of the
autocorrelation is `(1/2π) ∫ ‖hline f r‖² (ρ̄(r) - A₂ cos (r log 2)) dr`, from the explicit
formula and the one-prime truncation of the prime side. -/
theorem zeroSum_autocorr_primeTwo {L : ℝ} (hL3 : L < Real.log 3) (f : WindowCoreAt L) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (autocorr f.1) ρ =
      (((1 / (2 * Real.pi)) * ∫ r : ℝ, targetTwo r * ‖hline f.1 r‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hf, hk, hs⟩ := f.2
  rw [(GppExplicitFormulaAssembly.explicit_formula_zeroSum hf).2]
  unfold weilForm
  rw [poleTerm_autocorr_eq_zero hf hk, GppArchimedeanFrequencySplit.archimedeanTerm_autocorr_eq hf,
    GppRungOneReductionTwo.primeSide_eq_two (autocorr_hasSupportIn hs) hL3]
  congr 1
  have hev : autocorr f.1 (-(Real.log 2)) = autocorr f.1 (Real.log 2) :=
    GppExplicitFormulaAssembly.autocorr_even f.1 (Real.log 2)
  rw [hev, GppRungOneReduction.autocorr_eq_integral_cos hf (Real.log 2)]
  have hcos : Integrable (fun r : ℝ => ‖hline f.1 r‖ ^ 2 * Real.cos (r * Real.log 2)) := by
    have h := integrable_bdd_mul_profileAt (L := L)
      (u := fun r : ℝ => Real.cos (r * Real.log 2)) (by fun_prop)
      ⟨1, fun r => Real.abs_cos_le_one _⟩ ⟨f.1, hf, hk, hs⟩
    refine h.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only
    ring
  have hrho : Integrable (fun r : ℝ => ‖hline f.1 r‖ ^ 2 * rhoBar r) :=
    (integrable_rhoBar_profileAt f).congr (Filter.Eventually.of_forall fun r => by
      simp only; ring)
  have hsplit : (∫ r : ℝ, targetTwo r * ‖hline f.1 r‖ ^ 2) =
      (∫ r : ℝ, ‖hline f.1 r‖ ^ 2 * rhoBar r) -
        GppRungOneReductionTwo.primeTwoA *
          ∫ r : ℝ, ‖hline f.1 r‖ ^ 2 * Real.cos (r * Real.log 2) := by
    rw [← integral_const_mul, ← integral_sub hrho (hcos.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [targetTwo, GppRungOneReductionTwo.primeTwoCos]
    ring
  rw [hsplit]
  have hrho' : (rhoBar = fun r => (Complex.digamma (GppArchimedeanFrequencySplit.zq r)).re -
      Real.log Real.pi) := rfl
  have hA : GppRungOneReductionTwo.primeTwoA = 2 * (Real.log 2 / Real.sqrt 2) := by
    unfold GppRungOneReductionTwo.primeTwoA
    ring
  rw [hA]
  simp only [rhoBar]
  ring

/-- **Exact class identification at scale `L < log 3`:** `ECorrWeightAt L w` holds exactly when
`w - targetTwo` annihilates `WindowCoreAt L`. -/
theorem ecorrWeightAt_iff_annihilatorAt {L : ℝ} (hL3 : L < Real.log 3) (w : ℝ → ℝ)
    (hw : ∀ f : WindowCoreAt L, Integrable (fun r : ℝ => w r * ‖hline f.1 r‖ ^ 2)) :
    ECorrWeightAt L w ↔ AnnihilatorAt L (fun r => w r - targetTwo r) := by
  have hkey : ∀ f : WindowCoreAt L,
      ((∫ r : ℝ, (w r - targetTwo r) * ‖hline f.1 r‖ ^ 2) =
        (∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2) - ∫ r : ℝ, targetTwo r * ‖hline f.1 r‖ ^ 2) := by
    intro f
    rw [← integral_sub (hw f) (integrable_targetTwo_profileAt f)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  unfold ECorrWeightAt AnnihilatorAt
  constructor
  · intro h f
    have hf := h f
    rw [zeroSum_autocorr_primeTwo hL3 f] at hf
    have hreal := Complex.ofReal_injective hf
    have hpi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    have := mul_left_cancel₀ hpi hreal
    rw [hkey f, this, sub_self]
  · intro h f
    rw [zeroSum_autocorr_primeTwo hL3 f]
    have hf := h f
    rw [hkey f] at hf
    have : (∫ r : ℝ, targetTwo r * ‖hline f.1 r‖ ^ 2) =
        ∫ r : ℝ, w r * ‖hline f.1 r‖ ^ 2 := by linarith
    rw [this]

/-- **The prime-2 falsifier.** In every window of scale `L < log 3` the weight
`targetTwo + cos (log 3 · r)` is in the class, even, continuous, of logarithmic growth, and not
a.e. equal to `targetTwo`. The surviving mode is the prime-3 lag. -/
theorem exists_ecorrWeightAt_even_continuous_logGrowth_not_ae_targetTwo {L : ℝ}
    (hL3 : L < Real.log 3) :
    ∃ w : ℝ → ℝ, ECorrWeightAt L w ∧ (∀ r : ℝ, w (-r) = w r) ∧ Continuous w ∧
      (∃ C : ℝ, ∀ r : ℝ, |w r| ≤ C + Real.log (2 + |r|)) ∧
      ¬ (w =ᵐ[MeasureTheory.volume] targetTwo) := by
  have hcosint : ∀ f : WindowCoreAt L,
      Integrable (fun r : ℝ => Real.cos (Real.log 3 * r) * ‖hline f.1 r‖ ^ 2) := fun f =>
    integrable_bdd_mul_profileAt (by fun_prop) ⟨1, fun r => Real.abs_cos_le_one _⟩ f
  refine ⟨fun r => targetTwo r + Real.cos (Real.log 3 * r), ?_, ?_, ?_, ?_, ?_⟩
  · have hint : ∀ f : WindowCoreAt L,
        Integrable (fun r : ℝ => (targetTwo r + Real.cos (Real.log 3 * r)) *
          ‖hline f.1 r‖ ^ 2) := by
      intro f
      refine ((integrable_targetTwo_profileAt f).add (hcosint f)).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
    rw [ecorrWeightAt_iff_annihilatorAt hL3 _ hint]
    intro f
    have h := cos_mul_annihilatorAt hL3 f
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h
    simp only [add_sub_cancel_left]
  · intro r
    simp only [targetTwo_even, mul_neg, Real.cos_neg]
  · exact targetTwo_continuous.add (by fun_prop)
  · obtain ⟨C, hC⟩ := targetTwo_log_growth
    refine ⟨C + 1, fun r => ?_⟩
    have h1 := hC r
    have h2 := Real.abs_cos_le_one (Real.log 3 * r)
    calc |targetTwo r + Real.cos (Real.log 3 * r)|
        ≤ |targetTwo r| + |Real.cos (Real.log 3 * r)| := abs_add_le _ _
      _ ≤ C + 1 + Real.log (2 + |r|) := by linarith
  · intro hae
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have := Real.exp_one_lt_d9
      have h3 : Real.exp 1 < 3 := by linarith
      rwa [Real.lt_log_iff_exp_lt (by norm_num)]
    have hlog3' : Real.log 3 < 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
      linarith
    have hne : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), targetTwo r + Real.cos (Real.log 3 * r) ≠
        targetTwo r := by
      intro r hr h
      have hc : 0 < Real.cos (Real.log 3 * r) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> nlinarith [hr.1, hr.2, Real.pi_gt_three]
      linarith
    have hmeas : volume (Set.Ioo (0 : ℝ) (1 / 2)) ≠ 0 := by simp
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
        {r | ¬ ((fun r => targetTwo r + Real.cos (Real.log 3 * r)) r = targetTwo r)} :=
      fun r hr => hne r hr
    exact hmeas (measure_mono_null hsub hae)

/-- **No finite window trivializes the annihilator class.** At every scale `L` the mode
`cos ((|L| + 1) r)` is a nonzero even continuous bounded annihilator of `WindowCoreAt L`. -/
theorem exists_annihilatorAt_cos_nonzero (L : ℝ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ r : ℝ, u (-r) = u r) ∧ (∀ r : ℝ, |u r| ≤ 1) ∧
      AnnihilatorAt L u ∧ u 0 = 1 := by
  refine ⟨fun r => Real.cos ((|L| + 1) * r), by fun_prop, ?_, fun r => Real.abs_cos_le_one _,
    cos_mul_annihilatorAt ?_, by simp⟩
  · intro r
    simp only [mul_neg, Real.cos_neg]
  · linarith [le_abs_self L]


/-! ## The prime-2 mode becomes visible once the window passes `log 2`

For `L > log 2` the class `WindowCoreAt L` contains a function with nonzero autocorrelation at lag
`log 2`: a three-bump combination `b(· + c) + b(· - c) - κ b` with `c = log 2 / 2` and
`κ = e^{c/2} + e^{-c/2}`, whose two exponential moments vanish identically (each translate of a
bump multiplies the moment by `e^{± x/2}`), and whose only surviving cross term in
`∫ f(y) f(y - log 2)` is `∫ b(y - c)²`. -/

section Visible

/-- A smooth bump vanishes at points of absolute value at least its outer radius. -/
theorem bump_zero_of_abs_ge (b : ContDiffBump (0 : ℝ)) {z : ℝ} (h : b.rOut ≤ |z|) : b z = 0 :=
  b.zero_of_le_dist (by simpa [Real.dist_eq] using h)

/-- Two bump values at points farther apart than `2 rOut` cannot both be nonzero. -/
theorem bump_mul_eq_zero (b : ContDiffBump (0 : ℝ)) {p q : ℝ} (h : 2 * b.rOut ≤ |p - q|) :
    b p * b q = 0 := by
  by_contra hne
  have hp : b p ≠ 0 := left_ne_zero_of_mul hne
  have hq : b q ≠ 0 := right_ne_zero_of_mul hne
  have hp' : |p| < b.rOut := by
    by_contra hh; exact hp (bump_zero_of_abs_ge b (not_lt.mp hh))
  have hq' : |q| < b.rOut := by
    by_contra hh; exact hq (bump_zero_of_abs_ge b (not_lt.mp hh))
  have : |p - q| ≤ |p| + |q| := abs_sub p q
  linarith

/-- Translating a function translates its spectral transform by the exponential factor. -/
theorem spectralTransform_translate (g : ℝ → ℝ) (x : ℝ) (s : ℂ) :
    spectralTransform (fun u => g (u - x)) s =
      Complex.exp ((s - 1 / 2) * x) * spectralTransform g s := by
  unfold spectralTransform
  set s' : ℂ := s - 1 / 2 with hs'
  have h : ∀ u : ℝ, ((g (u - x) : ℝ) : ℂ) * Complex.exp (s' * u) =
      (fun v : ℝ => Complex.exp (s' * x) * (((g v : ℝ) : ℂ) * Complex.exp (s' * v))) (u - x) := by
    intro u
    simp only
    have hexp : Complex.exp (s' * x) * Complex.exp (s' * ((u - x : ℝ) : ℂ)) =
        Complex.exp (s' * u) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((g (u - x) : ℝ) : ℂ) * Complex.exp (s' * u)
        = ((g (u - x) : ℝ) : ℂ) *
            (Complex.exp (s' * x) * Complex.exp (s' * ((u - x : ℝ) : ℂ))) := by rw [hexp]
      _ = _ := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h)]
  rw [integral_sub_right_eq_self (μ := volume)
    (fun v : ℝ => Complex.exp (s' * x) * (((g v : ℝ) : ℂ) * Complex.exp (s' * v))) x]
  rw [integral_const_mul]

/-- Integrability of a translated bump against the spectral kernel. -/
theorem integrable_translate_bump (b : ContDiffBump (0 : ℝ)) (x : ℝ) (s : ℂ) :
    Integrable (fun u : ℝ => (((b (u - x) : ℝ)) : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
  have hb : Continuous b := b.continuous
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp (hb.comp (continuous_id.sub continuous_const))).mul
      (by fun_prop)
  · refine HasCompactSupport.mul_right ?_
    refine HasCompactSupport.intro (isCompact_closedBall x b.rOut) (fun u hu => ?_)
    have hu' : b.rOut < dist u x := by simpa [Metric.mem_closedBall, not_le] using hu
    have : b (u - x) = 0 := bump_zero_of_abs_ge b (by rw [Real.dist_eq] at hu'; exact hu'.le)
    simp [this]

/-- Linearity of the spectral transform for the three-term combination. -/
theorem spectralTransform_comb {g₁ g₂ g₃ : ℝ → ℝ} (κ : ℝ) (s : ℂ)
    (h₁ : Integrable (fun u : ℝ => ((g₁ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)))
    (h₂ : Integrable (fun u : ℝ => ((g₂ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)))
    (h₃ : Integrable (fun u : ℝ => ((g₃ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))) :
    spectralTransform (fun u => g₁ u + g₂ u - κ * g₃ u) s =
      spectralTransform g₁ s + spectralTransform g₂ s - (κ : ℂ) * spectralTransform g₃ s := by
  unfold spectralTransform
  have h : ∀ u : ℝ, (((g₁ u + g₂ u - κ * g₃ u : ℝ)) : ℂ) * Complex.exp ((s - 1 / 2) * u) =
      ((g₁ u : ℂ) * Complex.exp ((s - 1 / 2) * u) +
        (g₂ u : ℂ) * Complex.exp ((s - 1 / 2) * u)) -
        (κ : ℂ) * ((g₃ u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
    intro u
    push_cast
    ring
  have hsum : Integrable (fun u : ℝ => ((g₁ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u) +
      ((g₂ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)) := h₁.add h₂
  rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_sub hsum (h₃.const_mul _),
    integral_add h₁ h₂, integral_const_mul]

/-- **A function of the enlarged class with nonzero autocorrelation at lag `log 2`.** -/
theorem exists_windowCoreAt_autocorr_log2_pos {L : ℝ} (hL : Real.log 2 < L) :
    ∃ f : WindowCoreAt L, 0 < autocorr f.1 (Real.log 2) := by
  set c : ℝ := Real.log 2 / 2 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : 0 < c := by positivity
  set δ : ℝ := min (c / 4) ((L - Real.log 2) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : δ ≤ c / 4 := min_le_left _ _
  have hδ2 : δ ≤ (L - Real.log 2) / 2 := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hbr : b.rOut = δ := rfl
  have hb : Continuous b := b.continuous
  set κ : ℝ := Real.exp (c / 2) + Real.exp (-(c / 2)) with hκ
  set F : ℝ → ℝ := fun u => b (u - (-c)) + b (u - c) - κ * b (u - 0) with hF
  have hFsupp : ∀ y : ℝ, L / 2 < |y| → F y = 0 := by
    intro y hy
    have e1 : b (y - (-c)) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr]
      have : |y| ≤ |y - (-c)| + |c| := by
        have := abs_sub (y - (-c)) c
        rwa [show y - (-c) - c = y by ring] at this
      rw [abs_of_pos hcpos] at this
      linarith
    have e2 : b (y - c) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr]
      have : |y| ≤ |y - c| + |c| := by
        have := abs_add_le (y - c) c
        rwa [show y - c + c = y by ring] at this
      rw [abs_of_pos hcpos] at this
      linarith
    have e3 : b (y - 0) = 0 := by
      apply bump_zero_of_abs_ge; rw [hbr, sub_zero]
      linarith
    simp only [hF, e1, e2, e3]
    ring
  have hFtest : IsTestFunction F := by
    refine ⟨?_, ?_⟩
    · have hd : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
      have t1 : ContDiff ℝ ∞ (fun u : ℝ => b (u - (-c))) :=
        hd.comp (contDiff_id.sub contDiff_const)
      have t2 : ContDiff ℝ ∞ (fun u : ℝ => b (u - c)) :=
        hd.comp (contDiff_id.sub contDiff_const)
      have t3 : ContDiff ℝ ∞ (fun u : ℝ => b (u - 0)) :=
        hd.comp (contDiff_id.sub contDiff_const)
      exact (t1.add t2).sub (contDiff_const.mul t3)
    · exact HasCompactSupport.intro (isCompact_closedBall 0 (L / 2)) (fun y hy => by
        apply hFsupp
        simpa [Metric.mem_closedBall, not_le] using hy)
  have hmom : ∀ s : ℂ, (s = 1 ∨ s = 0) → spectralTransform F s = 0 := by
    intro s hs
    have hint := integrable_translate_bump b
    have hcomb := spectralTransform_comb (g₁ := fun u => b (u - (-c)))
      (g₂ := fun u => b (u - c)) (g₃ := fun u => b (u - 0)) κ s
      (hint (-c) s) (hint c s) (hint 0 s)
    have hF' : spectralTransform F s = spectralTransform (fun u => b (u - (-c)) + b (u - c) - κ * b (u - 0)) s := rfl
    rw [hF', hcomb, spectralTransform_translate b (-c) s, spectralTransform_translate b c s,
      spectralTransform_translate b 0 s]
    rcases hs with rfl | rfl
    · have e1 : Complex.exp (((1 : ℂ) - 1 / 2) * ((-c : ℝ) : ℂ)) = (Real.exp (-(c / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e2 : Complex.exp (((1 : ℂ) - 1 / 2) * ((c : ℝ) : ℂ)) = (Real.exp (c / 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e3 : Complex.exp (((1 : ℂ) - 1 / 2) * (((0 : ℝ)) : ℂ)) = 1 := by simp
      rw [e1, e2, e3, hκ]; push_cast; ring
    · have e1 : Complex.exp (((0 : ℂ) - 1 / 2) * ((-c : ℝ) : ℂ)) = (Real.exp (c / 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e2 : Complex.exp (((0 : ℂ) - 1 / 2) * ((c : ℝ) : ℂ)) = (Real.exp (-(c / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have e3 : Complex.exp (((0 : ℂ) - 1 / 2) * (((0 : ℝ)) : ℂ)) = 1 := by simp
      rw [e1, e2, e3, hκ]; push_cast; ring
  refine ⟨⟨F, hFtest, ⟨hmom 1 (Or.inl rfl), hmom 0 (Or.inr rfl)⟩, hFsupp⟩, ?_⟩
  -- the only surviving term of `F y * F (y - log 2)` is `b (y - c) * b (y - c)`
  have hlog : Real.log 2 = 2 * c := by rw [hc]; ring
  have hprod : ∀ y : ℝ, F y * F (y - Real.log 2) = b (y - c) * b (y - c) := by
    intro y
    have hsep : ∀ p q : ℝ, c ≤ |p - q| → b p * b q = 0 := fun p q hpq =>
      bump_mul_eq_zero b (by rw [hbr]; linarith)
    have hAB : b (y - (-c)) * b (y - c) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - c) = 2 * c := by ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hAD : b (y - (-c)) * b (y - Real.log 2 - c) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - Real.log 2 - c) = 4 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hAE : b (y - (-c)) * b (y - Real.log 2 - 0) = 0 := hsep _ _ (by
      have : (y - (-c)) - (y - Real.log 2 - 0) = 3 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hBD : b (y - c) * b (y - Real.log 2 - c) = 0 := hsep _ _ (by
      have : (y - c) - (y - Real.log 2 - c) = 2 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hBE : b (y - c) * b (y - Real.log 2 - 0) = 0 := hsep _ _ (by
      have : (y - c) - (y - Real.log 2 - 0) = c := by rw [hlog]; ring
      rw [this, abs_of_pos hcpos])
    have hCB : b (y - 0) * b (y - c) = 0 := hsep _ _ (by
      have : (y - 0) - (y - c) = c := by ring
      rw [this, abs_of_pos hcpos])
    have hCD : b (y - 0) * b (y - Real.log 2 - c) = 0 := hsep _ _ (by
      have : (y - 0) - (y - Real.log 2 - c) = 3 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hCE : b (y - 0) * b (y - Real.log 2 - 0) = 0 := hsep _ _ (by
      have : (y - 0) - (y - Real.log 2 - 0) = 2 * c := by rw [hlog]; ring
      rw [this, abs_of_pos (by linarith)]; linarith)
    have hshift : y - Real.log 2 - (-c) = y - c := by rw [hlog]; ring
    simp only [hF]
    rw [hshift]
    linear_combination hAB + hAD - κ * hAE + hBD - κ * hBE - κ * hCB - κ * hCD + κ ^ 2 * hCE
  show 0 < autocorr F (Real.log 2)
  unfold autocorr
  rw [integral_congr_ae (Filter.Eventually.of_forall hprod)]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
  · exact (hb.comp (continuous_id.sub continuous_const)).mul
      (hb.comp (continuous_id.sub continuous_const))
  · refine HasCompactSupport.mul_right ?_
    refine HasCompactSupport.intro (isCompact_closedBall c b.rOut) (fun u hu => ?_)
    have hu' : b.rOut < dist u c := by simpa [Metric.mem_closedBall, not_le] using hu
    exact bump_zero_of_abs_ge b (by rw [Real.dist_eq] at hu'; exact hu'.le)
  · exact fun y => mul_self_nonneg _
  · have h0 : b (c - c) = 1 := by
      rw [sub_self]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    show b (c - c) * b (c - c) ≠ 0
    rw [h0]
    norm_num

/-- **The prime-2 mode `cos (log 2 · r)` is not an annihilator once the window passes `log 2`.** -/
theorem cos_log2_not_annihilatorAt {L : ℝ} (hL : Real.log 2 < L) :
    ¬ AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 2 * r)) := by
  intro hann
  obtain ⟨f, hf⟩ := exists_windowCoreAt_autocorr_log2_pos hL
  have h := hann f
  rw [GppRungOneReduction.autocorr_eq_integral_cos f.2.1 (Real.log 2)] at hf
  have h2 : (∫ r : ℝ, ‖hline f.1 r‖ ^ 2 * Real.cos (r * Real.log 2)) = 0 := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)) h
    simp only
    rw [mul_comm (Real.log 2) r]
    ring
  rw [h2, mul_zero] at hf
  exact lt_irrefl _ hf

/-- **Prime 2 is visible and prime 3 is not, in the window `log 2 < L < log 3`.** -/
theorem primeTwo_visible_primeThree_hidden {L : ℝ} (hL2 : Real.log 2 < L)
    (hL3 : L < Real.log 3) :
    ¬ AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 2 * r)) ∧
      AnnihilatorAt L (fun r : ℝ => Real.cos (Real.log 3 * r)) :=
  ⟨cos_log2_not_annihilatorAt hL2, cos_mul_annihilatorAt hL3⟩

end Visible

end GppECorrEnlargedWindow

#print axioms GppECorrEnlargedWindow.autocorr_at_lag_gt
#print axioms GppECorrEnlargedWindow.cos_mul_annihilatorAt
#print axioms GppECorrEnlargedWindow.annihilatorAt_mono
#print axioms GppECorrEnlargedWindow.annihilator_of_annihilatorAt
#print axioms GppECorrEnlargedWindow.zeroSum_autocorr_primeTwo
#print axioms GppECorrEnlargedWindow.ecorrWeightAt_iff_annihilatorAt
#print axioms GppECorrEnlargedWindow.exists_ecorrWeightAt_even_continuous_logGrowth_not_ae_targetTwo
#print axioms GppECorrEnlargedWindow.exists_annihilatorAt_cos_nonzero
#print axioms GppECorrEnlargedWindow.exists_windowCoreAt_autocorr_log2_pos
#print axioms GppECorrEnlargedWindow.cos_log2_not_annihilatorAt
#print axioms GppECorrEnlargedWindow.primeTwo_visible_primeThree_hidden
