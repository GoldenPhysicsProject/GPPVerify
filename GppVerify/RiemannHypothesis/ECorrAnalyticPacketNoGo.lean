/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrPaleyWienerFalsifier
import Mathlib.Tactic

/-!
# `e_corr`: analyticity and two packet values together do not select `rhoBar`

`ECorrFinitePacketNoGo` shows that no two linear packet functionals select `rhoBar` inside the
even, continuous, logarithmic-growth class: the remaining freedom (annihilator ∩ packet kernel)
contains a nonzero combination `modes c` of `cos r, cos 2r, cos 3r`. `ECorrPaleyWienerFalsifier`
shows that `cos` carries selector data. This module puts the two together:

* `selectorData_cos_mul`: `cos (v r)` carries selector data at exponent `0` for **every** real `v`
  (strip constant `exp (|v| / 2)`); selector data is not the annihilator condition, and the
  statement holds below `log 2` as well.
* `selectorData_const_mul`: selector data is stable under scalar multiples.
* `modes_selectorData`: every mode combination `modes c` carries selector data at exponent `0`.
* `exists_remainingFreedom_selectorData_not_ae_zero`: for any `TwoPacketSelector S`, the remaining
  freedom contains a perturbation that carries selector data at exponent `0`, is continuous and
  bounded, and is not a.e. zero. (The kernel step of the finite-packet no-go is run again here,
  because the witness there is not exposed as `modes c`.)
* `remainingFreedom_selector_intersection_nontrivial`: at every exponent `n`, the intersection of
  the remaining freedom with selector data is nontrivial.

Scope. Evenness, an entire extension with polynomial strip growth, and both packet values together
do not select `rhoBar`: the remaining freedom of any two packet functionals always contains a
perturbation with selector data at exponent `0`. Two samples of the lag transform plus analyticity
are therefore not the selecting data. The statements are about the lag-transform samples and the
analytic class only; the full lag transform (`SewingOperatorData.lagTransform`) is untouched by
this module, the modes here sit at lags `1, 2, 3`, all above `log 2`, and nothing here shows that
`rhoBar` carries `SelectorData` or concerns the Riemann Hypothesis.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing GppWindowCancellation
  GppArithmeticReflection GppPinCelestial GppECorrOperatorWeight GppECorrWeightUniqueness
  GppArchimedeanId GppECorrSewingGrowth GppECorrSelectorGrowth GppECorrTwoPacketSelector
  GppECorrFinitePacketNoGo

noncomputable section

namespace GppECorrAnalyticPacketNoGo

/-- `‖cos w‖ ≤ exp B` whenever `|Im w| ≤ B`. -/
theorem norm_cos_le_of_im_le {w : ℂ} {B : ℝ} (hw : |w.im| ≤ B) :
    ‖Complex.cos w‖ ≤ Real.exp B := by
  have hcos : Complex.cos w = (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2 :=
    rfl
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    have : (w * Complex.I).re = -w.im := by simp
    rw [this]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le w.im, le_abs_self w.im])
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    have : (-w * Complex.I).re = w.im := by simp
    rw [this]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le w.im, le_abs_self w.im])
  rw [hcos, norm_div]
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2']
  calc ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp B := by linarith

/-- **`cos (v r)` carries selector data at exponent `0` for every real `v`.** -/
theorem selectorData_cos_mul (v : ℝ) :
    SelectorData (fun r : ℝ => Real.cos (v * r)) 0 := by
  refine ⟨fun r => by simp only [mul_neg, Real.cos_neg],
    fun z => Complex.cos ((v : ℂ) * z), fun r => ?_, ?_⟩
  · simp [Complex.ofReal_cos]
  · refine ⟨(Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)),
      Real.exp (|v| / 2), (Real.exp_pos _).le, fun z hz => ?_⟩
    have him : |((v : ℂ) * z).im| ≤ |v| / 2 := by
      have : ((v : ℂ) * z).im = v * z.im := by simp
      rw [this, abs_mul]
      calc |v| * |z.im| ≤ |v| * (1 / 2) := by gcongr
        _ = |v| / 2 := by ring
    simpa using norm_cos_le_of_im_le him

/-- Selector data is stable under scalar multiples, at the same exponent. -/
theorem selectorData_const_mul {w : ℝ → ℝ} {n : ℕ} (a : ℝ) (hw : SelectorData w n) :
    SelectorData (fun r : ℝ => a * w r) n := by
  obtain ⟨hev, W, hW, hg⟩ := hw
  obtain ⟨C, hC, hbound⟩ := hg.strip_bound
  refine ⟨fun r => by simp only [hev r], fun z => (a : ℂ) * W z, fun r => ?_,
    ⟨(differentiable_const _).mul hg.entire, |a| * C, mul_nonneg (abs_nonneg a) hC,
      fun z hz => ?_⟩⟩
  · simp only [hW r]
    push_cast
    ring
  · calc ‖(a : ℂ) * W z‖ = |a| * ‖W z‖ := by rw [norm_mul]; simp
      _ ≤ |a| * (C * (1 + |z.re|) ^ n) :=
        mul_le_mul_of_nonneg_left (hbound z hz) (abs_nonneg a)
      _ = |a| * C * (1 + |z.re|) ^ n := by ring

/-- **Every mode combination carries selector data at exponent `0`.** -/
theorem modes_selectorData (c : Fin 3 → ℝ) : SelectorData (modes c) 0 := by
  have h1 := selectorData_const_mul (c 0) (selectorData_cos_mul 1)
  have h2 := selectorData_const_mul (c 1) (selectorData_cos_mul 2)
  have h3 := selectorData_const_mul (c 2) (selectorData_cos_mul 3)
  have e : modes c = fun r => (c 0 * Real.cos (1 * r) + c 1 * Real.cos (2 * r)) +
      c 2 * Real.cos (3 * r) := by
    funext r
    rw [modes_apply, one_mul]
  rw [e]
  exact selectorData_add (selectorData_add h1 h2) h3

/-- A mode combination that vanishes identically has vanishing coefficients. -/
theorem modes_eq_zero_imp (c : Fin 3 → ℝ) (hz : modes c = 0) : c = 0 := by
  have e0 : modes c 0 = 0 := by rw [hz]; rfl
  have e1 : modes c (Real.pi / 2) = 0 := by rw [hz]; rfl
  have e2 : modes c (Real.pi / 3) = 0 := by rw [hz]; rfl
  rw [modes_apply] at e0 e1 e2
  have c2pi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.cos_pi
  have c3pi : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]; simp
  have d2 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have d3 : Real.cos (3 * (Real.pi / 3)) = -1 := by
    rw [show 3 * (Real.pi / 3) = Real.pi by ring]; exact Real.cos_pi
  simp only [Real.cos_zero, mul_zero, mul_one] at e0
  rw [Real.cos_pi_div_two, c2pi, c3pi] at e1
  rw [Real.cos_pi_div_three, d2, d3] at e2
  have hb : c 1 = 0 := by linarith
  have ha : c 0 = 0 := by linarith
  have hc' : c 2 = 0 := by linarith
  funext i
  fin_cases i <;> simp [ha, hb, hc']

/-- **The kernel step, with the witness exposed as `modes c`.** Any two linear packet functionals
have a nonzero mode combination in the remaining freedom that is not a.e. zero. -/
theorem exists_modes_remainingFreedom_not_ae_zero (S : TwoPacketSelector) :
    ∃ c : Fin 3 → ℝ, RemainingFreedom S (modes c) ∧
      ¬ (modes c =ᵐ[MeasureTheory.volume] 0) := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ := (S.packet₁.prod S.packet₂).comp modes
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Module.finrank_prod]
    simp
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hφ : φ c = 0 := hc
  have hp1 : S.packet₁ (modes c) = 0 := by
    have := congrArg Prod.fst hφ
    simpa [φ] using this
  have hp2 : S.packet₂ (modes c) = 0 := by
    have := congrArg Prod.snd hφ
    simpa [φ] using this
  refine ⟨c, ⟨modes_annihilator c, hp1, hp2⟩, fun hae => hc0 ?_⟩
  exact modes_eq_zero_imp c
    ((Continuous.ae_eq_iff_eq volume (modes_continuous c) continuous_const).1 hae)

/-- **Analyticity plus two packet values do not select:** the remaining freedom of any two packet
functionals contains a perturbation carrying selector data at exponent `0`, continuous, bounded
and not a.e. zero. -/
theorem exists_remainingFreedom_selectorData_not_ae_zero (S : TwoPacketSelector) :
    ∃ u : ℝ → ℝ, RemainingFreedom S u ∧ SelectorData u 0 ∧
      Continuous u ∧ (∃ C : ℝ, ∀ r : ℝ, |u r| ≤ C) ∧
      ¬ (u =ᵐ[MeasureTheory.volume] 0) := by
  obtain ⟨c, hrf, hnae⟩ := exists_modes_remainingFreedom_not_ae_zero S
  exact ⟨modes c, hrf, modes_selectorData c, modes_continuous c,
    ⟨|c 0| + |c 1| + |c 2|, modes_bound c⟩, hnae⟩

/-- **The intersection of the remaining freedom with selector data is nontrivial at every
exponent**: the triviality hypothesis of the conditional uniqueness route fails even after
imposing both packet values. -/
theorem remainingFreedom_selector_intersection_nontrivial (S : TwoPacketSelector) (n : ℕ) :
    ¬ ∀ u : ℝ → ℝ, RemainingFreedom S u → SelectorData u n →
      (∀ f : WindowCore,
        Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) →
      ∀ r : ℝ, u r = 0 := by
  intro htriv
  obtain ⟨c, hrf, hnae⟩ := exists_modes_remainingFreedom_not_ae_zero S
  have h := htriv (modes c) hrf (selectorData_mono (Nat.zero_le n) (modes_selectorData c))
    (fun f => integrable_bdd_mul_profile (modes_continuous c)
      ⟨|c 0| + |c 1| + |c 2|, modes_bound c⟩ f)
  exact hnae (Filter.Eventually.of_forall fun r => h r)

end GppECorrAnalyticPacketNoGo

#print axioms GppECorrAnalyticPacketNoGo.selectorData_cos_mul
#print axioms GppECorrAnalyticPacketNoGo.selectorData_const_mul
#print axioms GppECorrAnalyticPacketNoGo.modes_selectorData
#print axioms GppECorrAnalyticPacketNoGo.exists_modes_remainingFreedom_not_ae_zero
#print axioms GppECorrAnalyticPacketNoGo.exists_remainingFreedom_selectorData_not_ae_zero
#print axioms GppECorrAnalyticPacketNoGo.remainingFreedom_selector_intersection_nontrivial
