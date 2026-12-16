/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.RankTwoProjectiveSystem
import Mathlib.Tactic

/-!
# Contact and sky instantiations of the rank-two projective system

Finite algebraic instantiations. The sky system carries `skyForm`;
the contact system carries its negation, the factor-exchange sign.
In both, gauge transition is identity on projective points, the
triple cocycle holds, and the quarter-turn moves every point.
`SkyContactIntertwiner` unique up to sign is next in sequence;
LeBrun is the external reference.
-/

namespace GppContactSkyInstantiations

open GppPolarizationSelectorNoGo GppRankTwoProjectiveSystem

/-- Contact form: negated sky form, factor-exchange sign. -/
def contactForm (x y : SkyPlane) : ℝ := -skyForm x y

theorem skyForm_quarterTurn (x : SkyPlane) :
    skyForm x (quarterTurn x) = x 0 ^ 2 + x 1 ^ 2 := by
  simp [skyForm, quarterTurn]
  ring

/-- Sky instantiation. -/
def skySystem : RankTwoProjectiveSystem SkyPlane where
  form := skyForm
  form_self := skyForm_self
  form_smul_left := by
    intro c x y
    simp [skyForm, Pi.smul_apply, smul_eq_mul]
    ring
  form_nondegenerate := fun x h => skyForm_nondegenerate h
  quarterTurn := quarterTurn
  form_quarterTurn_ne_zero := by
    intro x hx
    rw [skyForm_quarterTurn]
    intro h
    apply hx
    funext i
    fin_cases i
    · have h0 : x 0 = 0 := by
        have := add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.1 (this.1 h).1
      simp [h0]
    · have h1 : x 1 = 0 := by
        have := add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.1 (this.1 h).2
      simp [h1]

/-- Contact instantiation: negated form. -/
def contactSystem : RankTwoProjectiveSystem SkyPlane where
  form := contactForm
  form_self := by
    intro x
    simp [contactForm, skyForm_self]
  form_smul_left := by
    intro c x y
    simp [contactForm, skyForm, Pi.smul_apply, smul_eq_mul]
    ring
  form_nondegenerate := by
    intro x h
    apply skyForm_nondegenerate
    intro y
    have := h y
    simp [contactForm] at this
    exact this
  quarterTurn := quarterTurn
  form_quarterTurn_ne_zero := by
    intro x hx
    have h := skySystem.form_quarterTurn_ne_zero x hx
    exact neg_ne_zero.mpr h

/-- Quarter-turn moves the sky point of every gauge choice. -/
theorem sky_quarterTurn_point_ne (e : GaugeChoice (V := SkyPlane))
    (hJ : quarterTurn e.1 ≠ 0) :
    point ⟨quarterTurn e.1, hJ⟩ ≠ point e :=
  quarterTurn_point_ne skySystem e hJ

/-- Quarter-turn moves the contact point of every gauge choice. -/
theorem contact_quarterTurn_point_ne (e : GaugeChoice (V := SkyPlane))
    (hJ : quarterTurn e.1 ≠ 0) :
    point ⟨quarterTurn e.1, hJ⟩ ≠ point e :=
  quarterTurn_point_ne contactSystem e hJ

/-- Contact and sky forms are negatives: the sign is the whole
difference at this layer. -/
theorem contactForm_eq_neg_skyForm (x y : SkyPlane) :
    contactForm x y = -skyForm x y := rfl

end GppContactSkyInstantiations

#print axioms GppContactSkyInstantiations.skySystem
#print axioms GppContactSkyInstantiations.contactSystem
#print axioms GppContactSkyInstantiations.sky_quarterTurn_point_ne
#print axioms GppContactSkyInstantiations.contact_quarterTurn_point_ne
