/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrFinitePacketNoGo
import Mathlib.Tactic

/-!
# `e_corr`: the Paley–Wiener falsifier is true, `cos r` kills the analyticity selector

`ECorrSelectorGrowth` named the open proposition `PaleyWienerAnnihilatorExists`: a nonzero even
perturbation with an entire extension of polynomial growth in the strip `|Im z| ≤ 1/2` that
annihilates every core profile. This module proves it, with the witness `Real.cos`:

* `selectorData_cos : SelectorData Real.cos 0`. The extension is `Complex.cos`; for
  `|Im z| ≤ 1/2` each of `exp (± i z)` has norm at most `exp (1/2)`, so `‖cos z‖ ≤ exp (1/2)`.
* `paleyWienerAnnihilatorExists`. `Real.cos` annihilates every core profile
  (`cos_mul_annihilator` at lag `1 ≥ log 2`) and is integrable against core weights.
* `selector_intersection_nontrivial`: for every exponent `n`, the triviality hypothesis `htriv` of
  `selector_unique_of_trivial_intersection` is false. That conditional uniqueness route cannot be
  discharged.

Scope. Evenness, an entire extension and polynomial growth in the strip `|Im z| ≤ 1/2` do not
trivialize the annihilator intersection at any exponent, so analyticity and strip growth in this
form do not select `rhoBar`. This module does not claim that `rhoBar` itself carries `SelectorData`,
and does not claim a smaller-exponential-type selector works: the boundary mode `cos (log 2 · r)`
is already an annihilator (`cos_mul_annihilator` at `v = log 2`), so any type-based selector would
have to live strictly below `log 2`, which is a direction and not a result. The selecting data
remains the sewing operator itself.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppPacketPairing GppWindowCancellation
  GppArithmeticReflection GppPinCelestial GppECorrOperatorWeight GppECorrWeightUniqueness
  GppArchimedeanId GppECorrSelectorGrowth GppECorrFinitePacketNoGo

noncomputable section

namespace GppECorrPaleyWienerFalsifier

/-- `‖cos z‖ ≤ exp (1/2)` on the strip `|Im z| ≤ 1/2`. -/
theorem norm_cos_strip_le {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖Complex.cos z‖ ≤ Real.exp (1 / 2) := by
  have hcos : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := rfl
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp (1 / 2) := by
    rw [Complex.norm_exp]
    have : (z * Complex.I).re = -z.im := by simp
    rw [this]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le z.im, le_abs_self z.im])
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp (1 / 2) := by
    rw [Complex.norm_exp]
    have : (-z * Complex.I).re = z.im := by simp
    rw [this]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le z.im, le_abs_self z.im])
  rw [hcos, norm_div]
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2']
  calc ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp (1 / 2) := by linarith

/-- `cos` carries selector data at exponent `0`. -/
theorem selectorData_cos : SelectorData Real.cos 0 := by
  refine ⟨fun r => Real.cos_neg r, Complex.cos, fun r => (Complex.ofReal_cos r).symm, ?_⟩
  refine ⟨Complex.differentiable_cos, Real.exp (1 / 2), (Real.exp_pos _).le, fun z hz => ?_⟩
  simpa using norm_cos_strip_le hz

/-- `Real.cos` annihilates every core profile (lag `1 ≥ log 2`). -/
theorem cos_annihilator_one : Annihilator Real.cos := by
  have h := cos_mul_annihilator (v := 1) (by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith)
  simpa only [one_mul] using h

/-- `Real.cos` is integrable against every core profile weight. -/
theorem integrable_cos_profile (f : WindowCore) :
    Integrable (fun r : ℝ => Real.cos r * ‖hline f.1 r‖ ^ 2) :=
  integrable_bdd_mul_profile Real.continuous_cos ⟨1, fun r => Real.abs_cos_le_one r⟩ f

/-- **The Paley–Wiener falsifier holds**, witness `Real.cos`. -/
theorem paleyWienerAnnihilatorExists : PaleyWienerAnnihilatorExists :=
  ⟨Real.cos, 0, ⟨0, by simp⟩, selectorData_cos, cos_annihilator_one, integrable_cos_profile⟩

/-- **The conditional uniqueness route cannot be discharged:** at every exponent `n`, selector data
plus annihilation plus integrability does not force a perturbation to vanish, so the triviality
hypothesis `htriv` of `selector_unique_of_trivial_intersection` is false. -/
theorem selector_intersection_nontrivial (n : ℕ) :
    ¬ ∀ u : ℝ → ℝ, SelectorData u n → Annihilator u →
      (∀ f : WindowCore,
        Integrable (fun r : ℝ => u r * ‖hline f.1 r‖ ^ 2)) →
      ∀ r : ℝ, u r = 0 := by
  intro htriv
  have h0 := htriv Real.cos (selectorData_mono (Nat.zero_le n) selectorData_cos)
    cos_annihilator_one integrable_cos_profile 0
  simp at h0

end GppECorrPaleyWienerFalsifier

#print axioms GppECorrPaleyWienerFalsifier.norm_cos_strip_le
#print axioms GppECorrPaleyWienerFalsifier.selectorData_cos
#print axioms GppECorrPaleyWienerFalsifier.cos_annihilator_one
#print axioms GppECorrPaleyWienerFalsifier.integrable_cos_profile
#print axioms GppECorrPaleyWienerFalsifier.paleyWienerAnnihilatorExists
#print axioms GppECorrPaleyWienerFalsifier.selector_intersection_nontrivial
