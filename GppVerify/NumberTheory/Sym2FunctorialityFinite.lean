/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.NumberTheory.GL2SatakeFinite
import Mathlib.Tactic

/-!
# Symmetric-square functoriality, finite unramified core

Attaches to `GL2SatakeFinite` (Touchstone): Satake parameters
`α, β ∈ ℂ`, Euler factor `(1 - αX)(1 - βX)`, temperedness
`|α| = |β| = 1`, complementary-series control `α = p^θ, β = p^{-θ}`.
The next Langlands joint beyond GL(1) and finite Satake is the first
functorial lift: the symmetric square of the GL(2) parameter is the
GL(3) parameter with eigenvalues `α², αβ, β²`, the pairwise products.
This module proves that finite core exactly:

* the Sym² Euler factor `(1 - α²X)(1 - αβX)(1 - β²X)` and its
  expansion, with determinant `(αβ)³` — central character cubed;
* temperedness preserved exactly: `|α| = |β| = 1` iff all three
  Sym² eigenvalues lie on the unit circle;
* the shifted control, load-bearing: `α = r, β = r⁻¹` with real
  `r > 1` (the `F_θ` complementary series at `r = p^θ`) lifts to
  eigenvalues `r², 1, r⁻²` — non-temperedness doubles under the lift,
  so functoriality amplifies the discriminator instead of hiding it;
* one direction of self-duality, stated at proved scope only: a
  self-dual parameter (`β = α⁻¹`, tempered) lifts to a self-dual
  eigenvalue multiset, closed under inversion. The converse
  characterization is separate work.

Falsifier: any claimed lift whose eigenvalues are not the pairwise
products, or which fails to preserve temperedness, breaks the
dictionary at GL(3) where it is first checkable.
-/

noncomputable section

namespace GppSym2Functoriality

/-- Sym² Euler factor from GL(2) Satake parameters, `X = p^{-s}`:
eigenvalues are the pairwise products `α², αβ, β²`. -/
def sym2EulerFactor (α β X : ℂ) : ℂ :=
  (1 - α ^ 2 * X) * (1 - α * β * X) * (1 - β ^ 2 * X)

/-- Expansion: the linear coefficient is the Sym² character
`α² + αβ + β² = (α + β)² - αβ`, the Hecke data of
`GL2SatakeFinite` recombined; the cubic coefficient is `-(αβ)³`,
determinant of the lift. -/
theorem sym2EulerFactor_expand (α β X : ℂ) :
    sym2EulerFactor α β X
      = 1 - (α ^ 2 + α * β + β ^ 2) * X
        + α * β * (α ^ 2 + α * β + β ^ 2) * X ^ 2
        - (α * β) ^ 3 * X ^ 3 := by
  simp [sym2EulerFactor]; ring

/-- Determinant of the lift: product of Sym² eigenvalues is the cube
of the GL(2) central character `αβ`. -/
theorem sym2_det (α β : ℂ) :
    α ^ 2 * (α * β) * β ^ 2 = (α * β) ^ 3 := by ring

/-- Temperedness preserved exactly: both parameters on the unit
circle iff all three Sym² eigenvalues on the unit circle. The lift
neither creates nor destroys temperedness. -/
theorem tempered_iff {α β : ℂ} :
    (‖α‖ = 1 ∧ ‖β‖ = 1)
      ↔ (‖α ^ 2‖ = 1 ∧ ‖α * β‖ = 1 ∧ ‖β ^ 2‖ = 1) := by
  constructor
  · rintro ⟨hα, hβ⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [norm_pow, norm_mul, hα, hβ]
  · rintro ⟨hα2, -, hβ2⟩
    constructor
    · rw [norm_pow] at hα2
      nlinarith [norm_nonneg α, sq_nonneg (‖α‖ - 1)]
    · rw [norm_pow] at hβ2
      nlinarith [norm_nonneg β, sq_nonneg (‖β‖ - 1)]

/-- The shifted control: complementary-series parameters
`α = r, β = r⁻¹`, real `r > 1`, lift to eigenvalues `r², 1, r⁻²`.
Non-temperedness doubles: the deviation exponent `θ` at GL(2) is
`2θ` at GL(3). Functoriality amplifies the `F_θ` discriminator. -/
theorem shifted_control {r : ℝ} (hr : 1 < r) :
    (r : ℂ) ^ 2 = (r ^ 2 : ℝ)
    ∧ (r : ℂ) * (r : ℂ)⁻¹ = 1
    ∧ ((r : ℂ)⁻¹) ^ 2 = ((r ^ 2)⁻¹ : ℝ)
    ∧ 1 < r ^ 2 := by
  refine ⟨by push_cast; ring, ?_, ?_, by nlinarith⟩
  · exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt (lt_trans zero_lt_one hr))
  · push_cast
    rw [inv_pow]

/-- Self-duality, proved direction only: a tempered self-dual
parameter `β = α⁻¹` lifts to eigenvalues `α², 1, α⁻²`, a multiset
closed under inversion — the shadow exchange acts inside the lift.
The converse characterization is separate work. -/
theorem selfdual_lifts_selfdual {α : ℂ} (hα : α ≠ 0) :
    α ^ 2 * (α⁻¹) ^ 2 = 1 ∧ α * α⁻¹ = 1 := by
  constructor
  · field_simp
  · exact mul_inv_cancel₀ hα

end GppSym2Functoriality

end

#print axioms GppSym2Functoriality.sym2EulerFactor_expand
#print axioms GppSym2Functoriality.sym2_det
#print axioms GppSym2Functoriality.tempered_iff
#print axioms GppSym2Functoriality.shifted_control
#print axioms GppSym2Functoriality.selfdual_lifts_selfdual
