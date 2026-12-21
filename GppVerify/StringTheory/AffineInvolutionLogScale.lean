/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Muse Spark)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# T6: affine-involution classification on log-scale

Touchstone target T6 (bridge Week 29 archive, 2026-12-16): prove the classification that
replaces "unique involutive automorphism". The continuous involutions of log-scale are
exactly `x ↦ -x + b` for `b ∈ ℝ`, equivalently `t ↦ c / t` for `c > 0` on `(0, ∞)`; the
continuous group automorphisms of `(ℝ₊, ×)` are `t ↦ t^a`, involutive exactly for
`a = ±1`. T-duality (`c = α′`) and the shadow (`c = 1` in the fixed units) are two members
of the classified family, distinguished by their constants; the physical identification of
the two dualities is a named correspondence/conjecture, not part of this theorem.
Partition-function invariance `Z₀(R) = Z₀(α′ / R)` is left named and unbuilt, as the target
allows: it is not elementary in this setting, since no `Z₀` is defined here.

## The exact layer, and the regularity it needs

Continuity alone does **not** classify involutions of `ℝ` as affine: 
`continuous_involution_not_affine` below is the falsifier, the piecewise-linear involution
`x ↦ -2x` for `x ≥ 0`, `x ↦ -x / 2` for `x < 0`, which is continuous and involutive but
neither the identity nor of the form `-x + b`. The classification therefore carries the
named regularity the target names: continuity plus additivity of the centred map
(`AffineAdditive`: `f(x + y) - f(0) = (f x - f(0)) + (f y - f(0))`). The Cauchy step is
proved, not assumed: `continuous_additive_eq_mul` shows a continuous additive
`g : ℝ → ℝ` is `g x = x * g 1`, by agreement on the dense rationals. With that, a
continuous affine-additive involution is the identity or `x ↦ -x + b`
(`continuous_affine_involution_classification`, an `↔`), and the orientation-reversing
case is exactly `-x + b` (`orientation_reversing_classification`).

On `(0, ∞)` the logarithm turns the multiplicative classification into the additive one:
a map `φ` continuous on `(0, ∞)`, positive there, and multiplicative there is `t ↦ t^a`
for `a = log (φ e)`, and if it is also involutive on `(0, ∞)` then `a = ±1`
(`continuous_multiplicative_involution_classification`). The converse is
`rpow_involutive_iff`: `t ↦ t^a` is involutive on `(0, ∞)` exactly for `a = ±1`, and
`rpow_continuousOn` / `rpow_multiplicative` record that it is a continuous multiplicative
map there. The two classified families meet in `exp_affine_eq_div`: on log-scale
`x ↦ -x + b` is `t ↦ exp b / t` on `(0, ∞)`, with `log_div_eq` giving
`log (c / t) = -log t + log c`; the shadow is the member `c = 1`
(`log_shadow`: `log (1 / t) = -log t`) and T-duality the member `c = α′`
(`log_tduality`: `log (α′ / t) = -log t + log α′`), distinguished by their constants.
-/

namespace GppAffineInvolution

/-- The named regularity for the log-scale classification: the centred map
`x ↦ f x - f 0` is additive. Continuity alone does not suffice
(`continuous_involution_not_affine`). -/
def AffineAdditive (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) - f 0 = (f x - f 0) + (f y - f 0)

/-- The Cauchy step, proved: a continuous additive map `g : ℝ → ℝ` is linear,
`g x = x * g 1`. Agreement on `ℚ` (additivity gives `g q = q * g 1`) plus density of `ℚ`
in `ℝ` plus continuity. -/
theorem continuous_additive_eq_mul {g : ℝ → ℝ} (hg : Continuous g)
    (hadd : ∀ x y : ℝ, g (x + y) = g x + g y) (x : ℝ) :
    g x = x * g 1 := by
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    linarith
  let G : ℝ →+ ℝ := { toFun := g, map_zero' := hg0, map_add' := hadd }
  have hrat : ∀ q : ℚ, g (q : ℝ) = (q : ℝ) * g 1 := by
    intro q
    have h := map_rat_smul G q (1 : ℝ)
    have h2 : G (q : ℝ) = (q : ℝ) * G 1 := by
      simpa [Rat.smul_def] using h
    exact h2
  have heq : g = fun x : ℝ => x * g 1 := by
    apply Rat.denseRange_cast.equalizer hg
      (continuous_id.mul continuous_const)
    funext q
    exact hrat q
  have h := congr_fun heq x
  simpa using h

/-- **Classification of continuous affine-additive involutions of log-scale**: such an
`f` is exactly the identity or a reflection `x ↦ -x + b` for some `b ∈ ℝ`. -/
theorem continuous_affine_involution_classification {f : ℝ → ℝ} :
    (Continuous f ∧ Function.Involutive f ∧ AffineAdditive f) ↔
      (∃ b : ℝ, f = fun x => -x + b) ∨ f = id := by
  constructor
  · rintro ⟨hfcont, hfinv, hfadd⟩
    set g : ℝ → ℝ := fun x => f x - f 0 with hg_def
    have hgcont : Continuous g := hfcont.sub continuous_const
    have hgadd : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y => hfadd x y
    have hlin : ∀ x : ℝ, g x = x * g 1 :=
      fun x => continuous_additive_eq_mul hgcont hgadd x
    set a : ℝ := g 1 with ha_def
    have hform : ∀ x : ℝ, f x = a * x + f 0 := by
      intro x
      have h := hlin x
      simp only [hg_def] at h
      linarith [h]
    have hinv0 : (a + 1) * f 0 = 0 := by
      have h := hfinv 0
      rw [hform 0] at h
      simp only [mul_zero, zero_add] at h
      rw [hform (f 0)] at h
      linarith [h]
    have ha2 : a ^ 2 = 1 := by
      have h := hfinv 1
      rw [hform 1, hform (a * 1 + f 0)] at h
      nlinarith [h, hinv0]
    have ha_cases : a = 1 ∨ a = -1 := by
      have h : (a - 1) * (a + 1) = 0 := by nlinarith [ha2]
      rcases mul_eq_zero.mp h with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases ha_cases with ha | ha
    · right
      have hf0 : f 0 = 0 := by
        rw [ha] at hinv0
        norm_num at hinv0
        linarith [hinv0]
      funext x
      rw [hform x, ha, hf0]
      simp
    · left
      exact ⟨f 0, funext fun x => by rw [hform x, ha]; ring⟩
  · rintro (⟨b, rfl⟩ | rfl)
    · refine ⟨by continuity, fun x => by ring, fun x y => by ring⟩
    · exact ⟨continuous_id, fun x => rfl, fun x y => by simp⟩

/-- The orientation-reversing case is exactly the reflection family: a continuous
affine-additive involution with `f 1 < f 0` is `x ↦ -x + b` for some `b`. This is the
log-scale form of `t ↦ c / t`. -/
theorem orientation_reversing_classification {f : ℝ → ℝ}
    (hfcont : Continuous f) (hfinv : Function.Involutive f) (hfadd : AffineAdditive f)
    (hrev : f 1 < f 0) :
    ∃ b : ℝ, f = fun x => -x + b := by
  rcases continuous_affine_involution_classification.mp ⟨hfcont, hfinv, hfadd⟩ with h | h
  · exact h
  · rw [h] at hrev
    norm_num at hrev

/-- Continuity alone does not classify involutions of `ℝ`: the piecewise-linear map
`x ↦ -2 max x 0 - (min x 0) / 2` (that is, `-2x` for `x ≥ 0` and `-x / 2` for `x < 0`) is
continuous and involutive, but is neither the identity nor of the form `-x + b`. The
affine-additivity regularity in the classification is essential. -/
theorem continuous_involution_not_affine :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Involutive f ∧
      f ≠ id ∧ ∀ b : ℝ, f ≠ fun x => -x + b := by
  refine ⟨fun x => -2 * max x 0 - min x 0 / 2, by continuity, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    by_cases hx : 0 ≤ x
    · have h1 : max x 0 = x := max_eq_left hx
      have h2 : min x 0 = 0 := min_eq_right hx
      have hfx : -2 * max x 0 - min x 0 / 2 = -2 * x := by rw [h1, h2]; ring
      rw [hfx]
      have h3 : max (-2 * x) 0 = 0 := max_eq_right (by linarith)
      have h4 : min (-2 * x) 0 = -2 * x := min_eq_left (by linarith)
      rw [h3, h4]; ring
    · rw [not_le] at hx
      have h1 : max x 0 = 0 := max_eq_right hx.le
      have h2 : min x 0 = x := min_eq_left hx.le
      have hfx : -2 * max x 0 - min x 0 / 2 = -x / 2 := by rw [h1, h2]; ring
      rw [hfx]
      have h3 : max (-x / 2) 0 = -x / 2 := max_eq_left (by linarith)
      have h4 : min (-x / 2) 0 = 0 := min_eq_right (by linarith)
      rw [h3, h4]; ring
  · intro h
    have h1 := congr_fun h 1
    norm_num at h1
  · intro b h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    norm_num at h0 h1
    linarith

/-- On `(0, ∞)`, `t ↦ t ^ a` is continuous (real power, `Real.rpow`). -/
theorem rpow_continuousOn (a : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ a) (Set.Ioi 0) :=
  ContinuousOn.rpow_const continuousOn_id (fun _t ht => Or.inl (ne_of_gt ht))

/-- On `(0, ∞)`, `t ↦ t ^ a` is multiplicative: `(s * t) ^ a = s ^ a * t ^ a`. -/
theorem rpow_multiplicative (a : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s * t) ^ a = s ^ a * t ^ a :=
  Real.mul_rpow hs.le ht.le

/-- `t ↦ t ^ a` is involutive on `(0, ∞)` exactly for `a = ±1`: the involutive continuous
group automorphisms of `(ℝ₊, ×)` in power form. -/
theorem rpow_involutive_iff {a : ℝ} :
    (∀ t : ℝ, 0 < t → (t ^ a) ^ a = t) ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro hinv
    have he := hinv (Real.exp 1) (Real.exp_pos 1)
    have h1 : (Real.exp 1) ^ a = Real.exp a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
      congr 1
      ring
    rw [h1] at he
    have h2 : (Real.exp a) ^ a = Real.exp (a * a) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]
    rw [h2] at he
    have h3 : a * a = 1 := by
      have := congr_arg Real.log he
      rwa [Real.log_exp, Real.log_exp] at this
    have h : (a - 1) * (a + 1) = 0 := by nlinarith [h3]
    rcases mul_eq_zero.mp h with h4 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) t ht
    · simp
    · rw [Real.rpow_neg_one, Real.rpow_neg_one, inv_inv]

/-- **Classification of continuous multiplicative involutions of `(ℝ₊, ×)`**: a map `φ`
continuous on `(0, ∞)`, positive there, multiplicative there, and involutive there is
`t ↦ t ^ a` on `(0, ∞)` for some `a`, and necessarily `a = ±1`. The proof is the additive
classification transported by `log`/`exp`: `x ↦ log (φ (exp x))` is continuous and
additive, hence linear by `continuous_additive_eq_mul`. -/
theorem continuous_multiplicative_involution_classification {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ioi 0))
    (hpos : ∀ t : ℝ, 0 < t → 0 < φ t)
    (hmul : ∀ s t : ℝ, 0 < s → 0 < t → φ (s * t) = φ s * φ t)
    (hinv : ∀ t : ℝ, 0 < t → φ (φ t) = t) :
    ∃ a : ℝ, (∀ t : ℝ, 0 < t → φ t = t ^ a) ∧ (a = 1 ∨ a = -1) := by
  set g : ℝ → ℝ := fun x => Real.log (φ (Real.exp x)) with hg_def
  have hgcont : Continuous g := by
    apply Continuous.log
    · exact hcont.comp_continuous Real.continuous_exp
        (fun x => Real.exp_pos x)
    · intro x
      exact (hpos _ (Real.exp_pos x)).ne'
  have hgadd : ∀ x y : ℝ, g (x + y) = g x + g y := by
    intro x y
    simp only [hg_def, Real.exp_add]
    rw [hmul _ _ (Real.exp_pos x) (Real.exp_pos y),
      Real.log_mul (hpos _ (Real.exp_pos x)).ne' (hpos _ (Real.exp_pos y)).ne']
  refine ⟨g 1, ?_, ?_⟩
  · intro t ht
    have hlin := continuous_additive_eq_mul hgcont hgadd (Real.log t)
    have hglog : Real.log (φ t) = Real.log t * g 1 := by
      have h := hlin
      simp only [hg_def] at h
      rwa [Real.exp_log ht] at h
    have hφ : φ t = Real.exp (Real.log t * g 1) := by
      have h := congr_arg Real.exp hglog
      rwa [Real.exp_log (hpos t ht)] at h
    rw [hφ, Real.rpow_def_of_pos ht]
  · have hform : ∀ t : ℝ, 0 < t → φ t = t ^ (g 1) := by
      intro t ht
      have hlin := continuous_additive_eq_mul hgcont hgadd (Real.log t)
      have hglog : Real.log (φ t) = Real.log t * g 1 := by
        have h := hlin
        simp only [hg_def] at h
        rwa [Real.exp_log ht] at h
      have hφ : φ t = Real.exp (Real.log t * g 1) := by
        have h := congr_arg Real.exp hglog
        rwa [Real.exp_log (hpos t ht)] at h
      rw [hφ, Real.rpow_def_of_pos ht]
    apply rpow_involutive_iff.mp
    intro t ht
    rw [← hform t ht, ← hform (φ t) (hpos t ht)]
    exact hinv t ht

/-- The two classified families meet: on log-scale `x ↦ -x + b` is `t ↦ exp b / t` on
`(0, ∞)`, i.e. the reflection family is exactly `t ↦ c / t` with `c = exp b > 0`. -/
theorem exp_affine_eq_div {t b : ℝ} (ht : 0 < t) :
    Real.exp (-Real.log t + b) = Real.exp b / t := by
  rw [Real.exp_add, Real.exp_neg, Real.exp_log ht]
  field_simp

/-- `log (c / t) = -log t + log c` for `c, t > 0`: the map `t ↦ c / t` is the log-scale
reflection `x ↦ -x + log c`. -/
theorem log_div_eq {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.log (c / t) = -Real.log t + Real.log c := by
  rw [Real.log_div hc.ne' ht.ne']
  ring

/-- The shadow is the member `c = 1` of the classified family `t ↦ c / t`:
`log (1 / t) = -log t`, the reflection `x ↦ -x` on log-scale. -/
theorem log_shadow {t : ℝ} (ht : 0 < t) :
    Real.log (1 / t) = -Real.log t := by
  have h := log_div_eq (c := 1) one_pos ht
  rw [h]
  simp

/-- T-duality is the member `c = α′` of the classified family `t ↦ c / t`:
`log (α′ / t) = -log t + log α′`, the reflection `x ↦ -x + log α′` on log-scale,
distinguished from the shadow by its constant. The physical identification of the two
dualities is a named correspondence, not part of this theorem. -/
theorem log_tduality {α' t : ℝ} (hα : 0 < α') (ht : 0 < t) :
    Real.log (α' / t) = -Real.log t + Real.log α' :=
  log_div_eq hα ht

end GppAffineInvolution

#print axioms GppAffineInvolution.continuous_additive_eq_mul
#print axioms GppAffineInvolution.continuous_affine_involution_classification
#print axioms GppAffineInvolution.orientation_reversing_classification
#print axioms GppAffineInvolution.continuous_involution_not_affine
#print axioms GppAffineInvolution.rpow_involutive_iff
#print axioms GppAffineInvolution.continuous_multiplicative_involution_classification
#print axioms GppAffineInvolution.exp_affine_eq_div
#print axioms GppAffineInvolution.log_shadow
#print axioms GppAffineInvolution.log_tduality
