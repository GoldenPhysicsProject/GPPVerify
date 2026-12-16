/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.ContactSkyInstantiations
import Mathlib.Tactic

/-!
# Sky–contact intertwiner: falsifiers first, then uniqueness up to sign

An intertwiner carries the sky form to the contact form,
`contactForm (T x) (T y) = skyForm x y`, i.e. it flips the sign of
the symplectic form. Cheapest falsifiers first:

* No linear form-flipping map commutes with the quarter-turn:
  commuting forces `T e₁ = J (T e₀)`, and then the form condition at
  `(e₀, e₁)` reads `-(a² + c²) = 1`.
* Bare uniqueness up to sign is false for quarter-turn
  anticommuting intertwiners: reflection and swap both intertwine
  and neither is a sign of the other. The anticommuting family is a
  circle `a² + c² = 1`, not a sign.
* With the normalization that `T e₀` stays horizontal, uniqueness up
  to sign holds exactly: `T` is the reflection or its negative.

Finite algebraic layer only. LeBrun is the external reference for
the geometric contact/sky correspondence.
-/

namespace GppSkyContactIntertwiner

open GppPolarizationSelectorNoGo GppContactSkyInstantiations

/-- A sky–contact intertwiner: linear, carries sky form to contact
form, anticommutes with the quarter-turn. -/
structure SkyContactIntertwiner where
  /-- The underlying map. -/
  toFun : SkyPlane → SkyPlane
  /-- Additivity. -/
  map_add' : ∀ x y : SkyPlane, toFun (x + y) = toFun x + toFun y
  /-- Homogeneity. -/
  map_smul' : ∀ (c : ℝ) (x : SkyPlane), toFun (c • x) = c • toFun x
  /-- Carries the sky form to the contact form. -/
  form_flip : ∀ x y : SkyPlane,
    contactForm (toFun x) (toFun y) = skyForm x y
  /-- Anticommutes with the quarter-turn. -/
  anticommute : ∀ x : SkyPlane,
    toFun (quarterTurn x) = -quarterTurn (toFun x)

/-- **Falsifier: no quarter-turn-commuting form flip.** A linear map
carrying sky form to contact form cannot commute with `J`. -/
theorem no_commuting_form_flip (T : SkyPlane → SkyPlane)
    (hform : ∀ x y : SkyPlane,
      contactForm (T x) (T y) = skyForm x y)
    (hcomm : ∀ x : SkyPlane, T (quarterTurn x) = quarterTurn (T x)) :
    False := by
  have hJ : quarterTurn ![1, 0] = ![0, 1] := by
    funext i
    fin_cases i <;> simp [quarterTurn]
  have h1 := hform ![1, 0] ![0, 1]
  rw [← hJ, hcomm] at h1
  simp only [contactForm] at h1
  rw [skyForm_quarterTurn] at h1
  have hsky : skyForm ![1, 0] ![0, 1] = 1 := by simp [skyForm]
  rw [hsky] at h1
  nlinarith [sq_nonneg ((T ![1, 0]) 0), sq_nonneg ((T ![1, 0]) 1)]

/-- The reflection intertwiner `![x₀, -x₁]`. -/
def reflectionIntertwiner : SkyContactIntertwiner where
  toFun x := ![x 0, -x 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  form_flip := by
    intro x y
    simp [contactForm, skyForm]
    ring
  anticommute := by
    intro x
    funext i
    fin_cases i <;> simp [quarterTurn]

/-- The swap intertwiner `![x₁, x₀]`: bare uniqueness falsifier. -/
def swapIntertwiner : SkyContactIntertwiner where
  toFun x := ![x 1, x 0]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  form_flip := by
    intro x y
    simp [contactForm, skyForm]
    ring
  anticommute := by
    intro x
    funext i
    fin_cases i <;> simp [quarterTurn]

/-- **Falsifier: bare uniqueness up to sign is false.** Swap is not
a sign of reflection. -/
theorem swap_not_sign_reflection :
    ¬ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      swapIntertwiner.toFun =
        fun x => ε • reflectionIntertwiner.toFun x := by
  rintro ⟨ε, hε, h⟩
  have h0 := congrFun h ![1, 0]
  have h1 : (swapIntertwiner.toFun ![1, 0]) 1 = 1 := by
    simp [swapIntertwiner]
  rw [h0] at h1
  simp [reflectionIntertwiner, Pi.smul_apply, smul_eq_mul] at h1

/-- The circle equation: every intertwiner satisfies `a² + c² = 1`
for `T e₀ = ![a, c]`. -/
theorem intertwiner_circle (T : SkyContactIntertwiner) :
    (T.toFun ![1, 0]) 0 ^ 2 + (T.toFun ![1, 0]) 1 ^ 2 = 1 := by
  have hJ : quarterTurn ![1, 0] = ![0, 1] := by
    funext i
    fin_cases i <;> simp [quarterTurn]
  have hTe1 : T.toFun ![0, 1] = -quarterTurn (T.toFun ![1, 0]) := by
    rw [← hJ]
    exact T.anticommute ![1, 0]
  have h1 := T.form_flip ![1, 0] ![0, 1]
  rw [hTe1] at h1
  have hsky : skyForm ![1, 0] ![0, 1] = 1 := by simp [skyForm]
  rw [hsky] at h1
  simp only [contactForm, skyForm, quarterTurn, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  linarith [h1]

/-- **Normalized uniqueness up to sign.** If `T e₀` stays
horizontal, `T` is the reflection or its negative. -/
theorem normalized_unique_up_to_sign (T : SkyContactIntertwiner)
    (hnorm : (T.toFun ![1, 0]) 1 = 0) :
    T.toFun = reflectionIntertwiner.toFun ∨
      T.toFun = fun x => -reflectionIntertwiner.toFun x := by
  have hcirc := intertwiner_circle T
  rw [hnorm] at hcirc
  simp at hcirc
  have ha : (T.toFun ![1, 0]) 0 = 1 ∨ (T.toFun ![1, 0]) 0 = -1 := by
    have h : (T.toFun ![1, 0]) 0 ^ 2 = 1 := hcirc
    exact sq_eq_one_iff.1 h
  have hJ : quarterTurn ![1, 0] = ![0, 1] := by
    funext i
    fin_cases i <;> simp [quarterTurn]
  have hTe1 : T.toFun ![0, 1] = ![0, -((T.toFun ![1, 0]) 0)] := by
    have h : T.toFun ![0, 1] = -quarterTurn (T.toFun ![1, 0]) := by
      rw [← hJ]
      exact T.anticommute ![1, 0]
    rw [h]
    funext i
    fin_cases i <;> simp [quarterTurn, hnorm]
  have hTx : ∀ x : SkyPlane,
      T.toFun x = ![((T.toFun ![1, 0]) 0) * x 0,
        -((T.toFun ![1, 0]) 0) * x 1] := by
    intro x
    have hdecomp : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      funext i
      fin_cases i <;>
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hdecomp]
    rw [T.map_add', T.map_smul', T.map_smul', hTe1]
    funext i
    fin_cases i <;>
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hnorm] <;> ring
  rcases ha with ha | ha
  · left
    funext x
    rw [hTx x, ha]
    funext i
    fin_cases i <;> simp [reflectionIntertwiner]
  · right
    funext x
    rw [hTx x, ha]
    funext i
    fin_cases i <;> simp [reflectionIntertwiner]

end GppSkyContactIntertwiner

#print axioms GppSkyContactIntertwiner.no_commuting_form_flip
#print axioms GppSkyContactIntertwiner.reflectionIntertwiner
#print axioms GppSkyContactIntertwiner.swapIntertwiner
#print axioms GppSkyContactIntertwiner.swap_not_sign_reflection
#print axioms GppSkyContactIntertwiner.intertwiner_circle
#print axioms GppSkyContactIntertwiner.normalized_unique_up_to_sign
