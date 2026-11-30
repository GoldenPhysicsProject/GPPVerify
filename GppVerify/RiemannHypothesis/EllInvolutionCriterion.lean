/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Golden Eye's v13 §7.1)
-/
import GppVerify.RiemannHypothesis.WeilPositivityCriterion
import GppVerify.NumberTheory.WeightKShadow

/-!
# The paired-form positivity criterion for `L(E, s)`: positivity of the paired form ⟺ GRH(E)

`ellInvolution ρ = 2 − conj ρ` is the weight-2 shadow involution (`shadowK 2`), the elliptic-curve
counterpart of `zetaInvolution ρ = 1 − conj ρ`. Its fixed locus is the line `Re ρ = 1`.

For a set `Z` of spectral points closed under `ellInvolution`:

* `ell_pairedForm_nonneg_of_re_one`: if every `ρ ∈ Z` has `Re ρ = 1`, the paired form
  `pairedForm ellInvolution S c = Σ_{ρ ∈ S} conj(c(2 − conj ρ)) · c ρ` collapses to `Σ |c ρ|²` and is
  positive semidefinite on every finite `S ⊆ Z`;
* `re_eq_one_of_ell_pairedForm_nonneg`: if the paired form is positive semidefinite on every finite
  `S ⊆ Z`, every `ρ ∈ Z` has `Re ρ = 1` (`involution_fixed_of_pairedForm_nonneg` with `ι = ellInvolution`);
* `ell_criterion_iff`: the two assembled, **all of `Z` lies on `Re s = 1` iff the paired form is positive
  semidefinite on every finite subset of `Z`**.

For `Z` the set of nontrivial zeros of `L(E, s)`, this is the GRH(E) criterion: every nontrivial zero lies on
`Re s = 1` iff the Weil/Yakaboylu paired form is positive semidefinite on every finite subset of the zero set.
The hypothesis `hcl` (closure of `Z` under `ρ ↦ 2 − conj ρ`) is the functional equation
`Λ(s) = ±Λ(2 − s)` for real coefficients, supplied by the caller; the Lean tree carries no `L(E, s)`.
-/

open GppWeilCriterion GppWeightKShadow

noncomputable section

namespace GppEllCriterion

/-- **The elliptic-curve involution** `ρ ↦ 2 − ρ̄`, the weight-2 counterpart of `zetaInvolution`. -/
def ellInvolution (ρ : ℂ) : ℂ := 2 - (starRingEnd ℂ) ρ

theorem ellInvolution_eq_shadowK : ellInvolution = shadowK 2 := by
  funext ρ
  simp [ellInvolution, shadowK]

theorem ellInvolution_involutive (ρ : ℂ) : ellInvolution (ellInvolution ρ) = ρ := by
  simp [ellInvolution_eq_shadowK, shadowK_involutive]

/-- The fixed locus of `ellInvolution` is the line `Re ρ = 1`. -/
theorem ellInvolution_fixed_iff (ρ : ℂ) : ellInvolution ρ = ρ ↔ ρ.re = 1 := by
  rw [ellInvolution_eq_shadowK]
  exact shadowK_fixed_locus_ell ρ

/-- On a set with `Re ρ = 1` throughout, the paired form is the diagonal form `Σ |c ρ|²`. -/
theorem ell_pairedForm_nonneg_of_re_one {Z : Set ℂ} (h : ∀ ρ ∈ Z, ρ.re = 1)
    (S : Finset ℂ) (hS : ↑S ⊆ Z) (c : ℂ → ℂ) :
    0 ≤ (pairedForm ellInvolution S c).re := by
  have hdiag : pairedForm ellInvolution S c = ∑ ρ ∈ S, (starRingEnd ℂ) (c ρ) * c ρ := by
    apply Finset.sum_congr rfl
    intro ρ hρS
    rw [(ellInvolution_fixed_iff ρ).mpr (h ρ (hS hρS))]
  rw [hdiag]
  exact GppYakaboylu.diagonal_form_nonneg S c

/-- If the paired form is positive semidefinite on every finite subset of `Z` (closed under
`ellInvolution`), every point of `Z` has `Re ρ = 1`. -/
theorem re_eq_one_of_ell_pairedForm_nonneg {Z : Set ℂ} (hcl : ∀ ρ ∈ Z, ellInvolution ρ ∈ Z)
    (hpos : ∀ S : Finset ℂ, ↑S ⊆ Z → ∀ c : ℂ → ℂ, 0 ≤ (pairedForm ellInvolution S c).re)
    {ρ : ℂ} (hρ : ρ ∈ Z) : ρ.re = 1 :=
  (ellInvolution_fixed_iff ρ).mp
    (involution_fixed_of_pairedForm_nonneg (fun σ _ => ellInvolution_involutive σ) hcl hpos hρ)

/-- **The criterion.** For `Z` closed under `ρ ↦ 2 − conj ρ`: every point of `Z` has `Re ρ = 1` iff the
paired form is positive semidefinite on every finite subset of `Z`. -/
theorem ell_criterion_iff {Z : Set ℂ} (hcl : ∀ ρ ∈ Z, ellInvolution ρ ∈ Z) :
    (∀ ρ ∈ Z, ρ.re = 1) ↔
      (∀ S : Finset ℂ, ↑S ⊆ Z → ∀ c : ℂ → ℂ, 0 ≤ (pairedForm ellInvolution S c).re) :=
  ⟨fun h S hS c => ell_pairedForm_nonneg_of_re_one h S hS c,
    fun hpos _ hρ => re_eq_one_of_ell_pairedForm_nonneg hcl hpos hρ⟩

end GppEllCriterion

#print axioms GppEllCriterion.ell_criterion_iff
