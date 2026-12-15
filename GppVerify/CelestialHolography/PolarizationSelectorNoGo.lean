/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.CelestialHolography.AmbitwistorContactExchange
import Mathlib.Tactic

/-!
# Polarization selector no-go, finite layer

The googly intertwiner carries `e` as gauge data. The sky/Jacobi
structure cannot canonically select a polarization: the diagonal
quarter-turn and boost preserve the sky symplectic form (and with
it the contact/exchange structure built from it, cf.
`GppAmbitwistorContactExchange.factor_exchange_negates_potential`),
yet they have no common nonzero fixed vector. A canonical
selector would output a nonzero vector fixed by every symmetry of
the structure; none exists (`no_canonical_polarization_selector`).

Type mismatch behind the no-go: on this finite model `skyForm`
is symplectic — alternating (`skyForm_self`) and nondegenerate
(`skyForm_nondegenerate`). The Lagrangian object in the geometric
picture is the sky plane inside the ambient space, not this
two-dimensional model; no structure-preserving identification
selects a polarization vector inside the plane.

What survives the no-go is projective in form: rays are preserved
as rays under rescaling gauge (`ray_scaling`). Whether the
intertwiner is canonical projectively, with `e`-transition the
identity on ray coordinates, is the gauge-cocycle layer next in
the sequence
(`PolarizationGaugeCocycle`, `RankTwoProjectiveSystem`,
Contact/Sky instantiations, `SkyContactIntertwiner` unique up to
sign, LeBrun external named).

Schwarzian falsifier, corrected form recorded here: the
Schwarzschild/RN/Einstein class is the null test `P(k,k) = 0`;
the discriminating example is flat FLRW `a = t^p` with
`Ric(k,k) = 2p/t²`, prediction `{τ,r} = Ric(k_aff,k_aff)`.
-/

namespace GppPolarizationSelectorNoGo

/-- The sky plane, finite model: `ℝ²` with its symplectic form. -/
abbrev SkyPlane := Fin 2 → ℝ

/-- Sky symplectic form `ω(x,y) = x₀y₁ - x₁y₀`. -/
def skyForm (x y : SkyPlane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- Diagonal quarter-turn `J(x₀,x₁) = (-x₁,x₀)`. -/
def quarterTurn (x : SkyPlane) : SkyPlane := ![-(x 1), x 0]

/-- Diagonal boost `B_t(x₀,x₁) = (e^t x₀, e^{-t} x₁)`. -/
noncomputable def boost (t : ℝ) (x : SkyPlane) : SkyPlane :=
  ![Real.exp t * x 0, Real.exp (-t) * x 1]

/-- The quarter-turn preserves the sky form. -/
theorem quarterTurn_preserves_skyForm (x y : SkyPlane) :
    skyForm (quarterTurn x) (quarterTurn y) = skyForm x y := by
  simp [skyForm, quarterTurn]
  ring

/-- The boost preserves the sky form. -/
theorem boost_preserves_skyForm (t : ℝ) (x y : SkyPlane) :
    skyForm (boost t x) (boost t y) = skyForm x y := by
  simp only [skyForm, boost, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (x 0 * y 1) * h - (x 1 * y 0) * h2

/-- The quarter-turn has no nonzero fixed vector. -/
theorem quarterTurn_fixed_eq_zero {x : SkyPlane}
    (h : quarterTurn x = x) : x = 0 := by
  have h0 : -(x 1) = x 0 := by
    have := congrFun h 0
    simpa [quarterTurn] using this
  have h1 : x 0 = x 1 := by
    have := congrFun h 1
    simpa [quarterTurn] using this
  have hx1 : x 1 = 0 := by linarith
  funext i
  fin_cases i <;> simp_all

/-- **No canonical polarization selector.** A selector outputting a
nonzero vector fixed by the quarter-turn symmetry of the sky
structure does not exist; `e` is gauge data, not canonical data. -/
theorem no_canonical_polarization_selector :
    ¬ ∃ e : SkyPlane, e ≠ 0 ∧ quarterTurn e = e := by
  rintro ⟨e, hne, hfix⟩
  exact hne (quarterTurn_fixed_eq_zero hfix)

/-- Alternating property of the symplectic form: it vanishes on
the diagonal. -/
theorem skyForm_self (x : SkyPlane) : skyForm x x = 0 := by
  simp [skyForm]; ring

/-- Slice form is nondegenerate: a vector pairing to zero with
everything is zero. Together with the alternating property this
makes `skyForm` symplectic on the finite model. -/
theorem skyForm_nondegenerate {x : SkyPlane}
    (h : ∀ y : SkyPlane, skyForm x y = 0) : x = 0 := by
  have h0 := h ![0, 1]
  have h1 := h ![1, 0]
  simp [skyForm] at h0 h1
  funext i
  fin_cases i <;> simp_all

/-- Rays are gauge-invariant: rescaling `e` stays on the same ray,
the projective canonicity that survives the no-go. -/
theorem ray_scaling (c : ℝ) (e : SkyPlane) (i : Fin 2) :
    (c • e) i = c * e i := by
  simp [Pi.smul_apply, smul_eq_mul]

end GppPolarizationSelectorNoGo

#print axioms GppPolarizationSelectorNoGo.quarterTurn_preserves_skyForm
#print axioms GppPolarizationSelectorNoGo.boost_preserves_skyForm
#print axioms GppPolarizationSelectorNoGo.no_canonical_polarization_selector
#print axioms GppPolarizationSelectorNoGo.skyForm_nondegenerate
