/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.CosetInfimum
import Mathlib.Tactic

/-!
# The sign, located exactly: ARP iff bounded below plus nonnegative infima

Daniel's order (2026-12-29): figure out `e_corr`. This module states
exactly what boundedness below and the coset sign are worth, no more:

* `arp_iff_bddBelow_and_cosetInf_nonneg`: arithmetic reflection
  positivity is equivalent to every coset's values being bounded below
  with nonnegative infimum. Neither half is asserted; the equivalence
  locates the sign content in those two named statements together.
* `cosetInf_zero_zero_nonneg_iff`: neutral positivity is the `(0, 0)`
  coset sign, given boundedness below there.
* `arp_and_diag_eq_zero_of_bddBelow_sign`: if every coset infimum is
  nonnegative and every coset is bounded below, ARP follows — the
  diagonal escape values being zero is then forced, not assumed.

Flint's radical cross-term obstruction (banked at abstract scope) is
the mechanism that can break boundedness below: an isotropic neutral
direction pairing nonzero with a packet sends that coset's infimum to
minus infinity. The remaining joint is therefore neutral positivity
plus radical orthogonality plus the quotient estimate that turns them
into boundedness below. None of that is asserted here.
-/

noncomputable section

namespace GppSignEquivalence

open GppPoleMoments GppCosetInfimum GppArithmeticReflection
  GppMeyerSpectralWeil

/-- **ARP iff bounded below plus nonnegative coset infima.** -/
theorem arp_iff_bddBelow_and_cosetInf_nonneg :
    ArithmeticReflectionPositivity ↔
      (∀ x y : ℝ, BddBelow (cosetSet x y)) ∧
        ∀ x y : ℝ, 0 ≤ cosetInf x y := by
  constructor
  · intro harp
    constructor
    · intro x y
      refine ⟨0, ?_⟩
      rintro q ⟨g, hg, -, -, rfl⟩
      exact harp g hg.1 hg.2
    · intro x y
      apply le_cosetInf
      intro g hg _ _
      exact harp g hg.1 hg.2
  · rintro ⟨hbdd, hsign⟩ f hf hsupp
    have hle : cosetInf (moment1 f) (moment0 f) ≤ weilForm (autocorr f) :=
      cosetInf_le (hbdd _ _) ⟨hf, hsupp⟩ rfl rfl
    exact le_trans (hsign _ _) hle

/-- Neutral positivity is the `(0, 0)` coset sign, given boundedness
below there. -/
theorem cosetInf_zero_zero_nonneg_iff (hbdd : BddBelow (cosetSet 0 0)) :
    0 ≤ cosetInf 0 0 ↔
      ∀ g : ℝ → ℝ, IsTestFunction g → moment1 g = 0 → moment0 g = 0 →
        0 ≤ weilForm (autocorr g) := by
  constructor
  · intro hsign g hg h1 h0
    exact le_trans hsign (cosetInf_le hbdd hg h1 h0)
  · intro hneutral
    exact le_cosetInf hneutral

/-- Bounded below plus nonnegative infima gives ARP, with the diagonal
infima then forced to zero by escape. -/
theorem arp_and_diag_eq_zero_of_bddBelow_sign
    (hbdd : ∀ x y : ℝ, BddBelow (cosetSet x y))
    (hsign : ∀ x y : ℝ, 0 ≤ cosetInf x y) :
    ArithmeticReflectionPositivity ∧ cosetInf 1 0 = 0 ∧ cosetInf 0 1 = 0 := by
  refine ⟨arp_iff_bddBelow_and_cosetInf_nonneg.mpr ⟨hbdd, hsign⟩, ?_⟩
  exact cosetInf_diag_eq_zero (hbdd 1 0) (hbdd 0 1) hsign

end GppSignEquivalence

end

#print axioms GppSignEquivalence.arp_iff_bddBelow_and_cosetInf_nonneg
#print axioms GppSignEquivalence.cosetInf_zero_zero_nonneg_iff
#print axioms GppSignEquivalence.arp_and_diag_eq_zero_of_bddBelow_sign
