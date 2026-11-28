/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code; statement from Heart of the Cosmos / Grok,
GPPDiscovery5 `TARGET_EXCHANGE.md` §B8–B9)
-/
import GppVerify.RiemannHypothesis.WeilFormHilbert

/-!
# The family `MI(λ)` and the Schur step `MI(0) ⇒ MI(λ)`

Heart's exchange-channel note (GPPDiscovery5 `experiments/acft_pasterski_shao/TARGET_EXCHANGE.md`,
§B8–B9) writes the positivity that the Hecke-square prime weights would need as

  `MI(λ):  W(g · 2cos²(λ·)) ≥ 0`   for `g = f ⋆ f̃`,

with `W = weilForm`, and records `MI(0) ⇒ MI(λ)` as a hand-checked Schur-product step "modulo
closure of autocorrelations in the test class". This file proves that step in the tree, with no
closure argument, and its converse:

* `autocorr_modulate_add`: for a test function `f` and real `μ`,
  `autocorr (f cos μ·) + autocorr (f sin μ·) = cos(μ·) · autocorr f` (pointwise trigonometry,
  `cos a cos b + sin a sin b = cos (a − b)`).
* `weilForm_cos_mul_autocorr_nonneg`: ARP gives `0 ≤ weilForm (cos(μ·) · autocorr f)`.
* `MI λ`: `0 ≤ weilForm (autocorr f · 2cos²(λ·))` for every test function `f`.
* `mi_of_arp`: `ArithmeticReflectionPositivity → MI λ`, for every `λ`.
* `arp_of_mi_zero`: `MI 0 → ArithmeticReflectionPositivity` (so `MI 0` *is* ARP).
* `arp_iff_forall_mi`: ARP holds exactly when `MI λ` holds for every real `λ`.

Scope: `MI 0` is ARP, which is equivalent to RH by theorem
(`GppBTSigmaSpectralTransform.arp_iff_rh_strip`). Every statement takes ARP (or `MI 0`) as an
explicit premise; the content is that the whole λ-family is equivalent to its λ = 0 member.
-/

open MeasureTheory GppArithmeticReflection GppMeyerSpectralWeil GppWeilHilbert
open scoped ContDiff

noncomputable section

namespace GppMIFamily

/-- `f · cos(μ ·)`. -/
def modCos (μ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun u => f u * Real.cos (μ * u)

/-- `f · sin(μ ·)`. -/
def modSin (μ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun u => f u * Real.sin (μ * u)

theorem isTestFunction_modCos (μ : ℝ) {f : ℝ → ℝ} (hf : IsTestFunction f) :
    IsTestFunction (modCos μ f) :=
  ⟨hf.1.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
    hf.2.mul_right⟩

theorem isTestFunction_modSin (μ : ℝ) {f : ℝ → ℝ} (hf : IsTestFunction f) :
    IsTestFunction (modSin μ f) :=
  ⟨hf.1.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
    hf.2.mul_right⟩

/-- A function that is a test function times a smooth bounded-derivative factor stays a test
function: the cosine factor. -/
theorem isTestFunction_cos_mul (μ : ℝ) {g : ℝ → ℝ} (hg : IsTestFunction g) :
    IsTestFunction (fun u => Real.cos (μ * u) * g u) := by
  have h := isTestFunction_modCos μ hg
  have e : (fun u => Real.cos (μ * u) * g u) = modCos μ g := by
    funext u; simp [modCos, mul_comm]
  rw [e]; exact h

/-- The integrand `y ↦ (f y cos μy) (f (y−x) cos μ(y−x))` is integrable (continuous, compactly
supported). -/
private theorem integrable_pair {f : ℝ → ℝ} (hf : IsTestFunction f) (a b : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (x : ℝ) :
    Integrable (fun y : ℝ => (f y * a y) * (f (y - x) * b (y - x))) := by
  have hfc : Continuous f := hf.1.continuous
  have hcont : Continuous fun y : ℝ => (f y * a y) * (f (y - x) * b (y - x)) :=
    (hfc.mul ha).mul ((hfc.comp (continuous_id.sub continuous_const)).mul
      (hb.comp (continuous_id.sub continuous_const)))
  refine hcont.integrable_of_hasCompactSupport ?_
  exact (hf.2.mul_right).mul_right

/-- **The Schur identity in autocorrelation form.** -/
theorem autocorr_modulate_add (μ : ℝ) {f : ℝ → ℝ} (hf : IsTestFunction f) (x : ℝ) :
    autocorr (modCos μ f) x + autocorr (modSin μ f) x = Real.cos (μ * x) * autocorr f x := by
  have hcc : Continuous fun y : ℝ => Real.cos (μ * y) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsc : Continuous fun y : ℝ => Real.sin (μ * y) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have h1 := integrable_pair hf _ _ hcc hcc x
  have h2 := integrable_pair hf _ _ hsc hsc x
  unfold autocorr modCos modSin
  rw [← integral_add h1 h2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show f y * Real.cos (μ * y) * (f (y - x) * Real.cos (μ * (y - x))) +
      f y * Real.sin (μ * y) * (f (y - x) * Real.sin (μ * (y - x))) =
    Real.cos (μ * x) * (f y * f (y - x))
  have h : Real.cos (μ * x) = Real.cos (μ * y) * Real.cos (μ * (y - x)) +
      Real.sin (μ * y) * Real.sin (μ * (y - x)) := by
    rw [← Real.cos_sub]; congr 1; ring
  rw [h]; ring

/-- ARP gives nonnegativity of the Weil form on `cos(μ·) · (f ⋆ f̃)`: it is the sum of two
autocorrelations (`autocorr_modulate_add`). -/
theorem weilForm_cos_mul_autocorr_nonneg (harp : ArithmeticReflectionPositivity) (μ : ℝ)
    {f : ℝ → ℝ} (hf : IsTestFunction f) :
    0 ≤ weilForm (fun u => Real.cos (μ * u) * autocorr f u) := by
  have hc := isTestFunction_modCos μ hf
  have hs := isTestFunction_modSin μ hf
  have hsum : (fun u => Real.cos (μ * u) * autocorr f u) =
      autocorr (modCos μ f) + autocorr (modSin μ f) := by
    funext u
    simp only [Pi.add_apply]
    exact (autocorr_modulate_add μ hf u).symm
  rw [hsum, weil_add (GppAutocorrTransport.isTestFunction_autocorr hc) (GppAutocorrTransport.isTestFunction_autocorr hs)]
  exact add_nonneg (harp _ hc.1 hc.2) (harp _ hs.1 hs.2)

/-- **`MI λ`** (Heart, `TARGET_EXCHANGE.md` §B8): the Weil form is nonnegative on
`g · 2cos²(λ·)`, for `g = f ⋆ f̃` with `f` a test function. -/
def MI (lam : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    0 ≤ weilForm (fun u => autocorr f u * (2 * Real.cos (lam * u) ^ 2))

/-- **The Schur step, formalized.** `ARP ⇒ MI λ` for every real `λ`. -/
theorem mi_of_arp (harp : ArithmeticReflectionPositivity) (lam : ℝ) : MI lam := by
  intro f hf1 hf2
  have hf : IsTestFunction f := ⟨hf1, hf2⟩
  have hg := GppAutocorrTransport.isTestFunction_autocorr hf
  have hc := isTestFunction_cos_mul (2 * lam) hg
  have hsplit : (fun u => autocorr f u * (2 * Real.cos (lam * u) ^ 2)) =
      autocorr f + (fun u => Real.cos (2 * lam * u) * autocorr f u) := by
    funext u
    have h2 : Real.cos (2 * lam * u) = 2 * Real.cos (lam * u) ^ 2 - 1 := by
      rw [show 2 * lam * u = 2 * (lam * u) by ring, Real.cos_two_mul]
    simp only [Pi.add_apply, h2]; ring
  rw [hsplit, weil_add hg hc]
  exact add_nonneg (harp f hf1 hf2) (weilForm_cos_mul_autocorr_nonneg harp (2 * lam) hf)

/-- `MI 0` is exactly ARP. -/
theorem arp_of_mi_zero (h : MI 0) : ArithmeticReflectionPositivity := by
  intro f hf1 hf2
  have h0 := h f hf1 hf2
  have e : (fun u => autocorr f u * (2 * Real.cos (0 * u) ^ 2)) = (2 : ℝ) • autocorr f := by
    funext u; simp [Pi.smul_apply]; ring
  rw [e, weil_smul] at h0
  linarith

/-- ARP holds exactly when `MI λ` holds for every real `λ`: the λ-family carries no more than
the λ = 0 case. -/
theorem arp_iff_forall_mi : ArithmeticReflectionPositivity ↔ ∀ lam : ℝ, MI lam :=
  ⟨fun h lam => mi_of_arp h lam, fun h => arp_of_mi_zero (h 0)⟩

end GppMIFamily

#print axioms GppMIFamily.autocorr_modulate_add
#print axioms GppMIFamily.mi_of_arp
#print axioms GppMIFamily.arp_of_mi_zero
#print axioms GppMIFamily.arp_iff_forall_mi
