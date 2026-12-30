/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.BoundedBelowEstimate
import GppVerify.RiemannHypothesis.CosetInfimum
import GppVerify.RiemannHypothesis.WeilSchurInstantiation
import Mathlib.Tactic

/-!
# The Weil cross estimate, named exactly

Daniel's order (2026-12-29): figure out `e_corr`. Bounded below for a
coset is exactly the cross-term estimate. This module instantiates
that equivalence at the Weil form:

* `cosetSet_eq_coset_values`: representatives with given moments are
  exactly neutral corrections of any one representative.
* `bddBelow_cosetSet_iff_weilCrossEstimate`: under neutral positivity,
  the coset at a packet's moments is bounded below iff there is a
  constant `C ≥ 0` with `(weilBilFun f g)² ≤ C * weilForm (autocorr g)`
  for every neutral test packet `g`.

The estimate is the named joint for the prime side: the cross pairing
of a fixed packet against neutral packets, controlled by the neutral
Weil value. It is not asserted. Its failure mode is exact: neutral
packets with Weil value decaying faster than the squared cross pairing
— near-radical directions that still see the packet.
-/

noncomputable section

namespace GppWeilCrossEstimate

open GppPoleMoments GppCosetInfimum GppArithmeticReflection
  GppMeyerSpectralWeil GppWeilHilbert GppWeilSchur GppPacketPairing

/-- The Weil cross estimate at a packet `f`. -/
def WeilCrossEstimate (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ, IsTestFunction g →
    moment1 g = 0 → moment0 g = 0 →
    (weilBilFun f g) ^ 2 ≤ C * weilForm (autocorr g)

/-- Neutral positivity in moment form. -/
def NeutralPositivity : Prop :=
  ∀ g : ℝ → ℝ, IsTestFunction g → moment1 g = 0 → moment0 g = 0 →
    0 ≤ weilForm (autocorr g)

theorem isTestFunction_add {f g : ℝ → ℝ} (hf : IsTestFunction f)
    (hg : IsTestFunction g) : IsTestFunction (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem isTestFunction_sub {f g : ℝ → ℝ} (hf : IsTestFunction f)
    (hg : IsTestFunction g) : IsTestFunction (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Representatives of a coset are neutral corrections. -/
theorem cosetSet_eq_coset_values {f : ℝ → ℝ} (hf : IsTestFunction f) :
    cosetSet (moment1 f) (moment0 f)
      = {q | ∃ k ∈ poleKilledSubmodule,
          q = GppInfSchur.Q weilBilin (⟨f, hf⟩ + k)} := by
  ext q
  constructor
  · rintro ⟨g, hg, h1, h0, rfl⟩
    refine ⟨⟨g - f, isTestFunction_sub hg hf⟩, ?_, ?_⟩
    · show PoleKilled (g - f)
      rw [poleKilled_iff_moments]
      constructor
      · have hneg : moment1 ((-1 : ℝ) • f) = -moment1 f := by
          rw [moment1_smul]
          ring
        have hadd : moment1 (g - f) = moment1 g - moment1 f := by
          have hfun : g - f = g + (-1 : ℝ) • f := by
            funext u
            simp [Pi.add_apply, Pi.sub_apply]
            ring
          rw [hfun, moment1_add hg (isTestFunction_smul (-1) hf), hneg]
          ring
        rw [hadd, h1, sub_self]
      · have hneg : moment0 ((-1 : ℝ) • f) = -moment0 f := by
          rw [moment0_smul]
          ring
        have hadd : moment0 (g - f) = moment0 g - moment0 f := by
          have hfun : g - f = g + (-1 : ℝ) • f := by
            funext u
            simp [Pi.add_apply, Pi.sub_apply]
            ring
          rw [hfun, moment0_add hg (isTestFunction_smul (-1) hf), hneg]
          ring
        rw [hadd, h0, sub_self]
    · have hsum : (⟨f, hf⟩ : testSubmodule) + ⟨g - f, isTestFunction_sub hg hf⟩
          = ⟨g, hg⟩ := by
        apply Subtype.ext
        simp
      rw [hsum, Q_weilBilin]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨f + k.1, isTestFunction_add hf k.2, ?_, ?_, ?_⟩
    · have hneutral : moment1 k.1 = 0 := by
        have h := (poleKilled_iff_moments k.1).mp hk
        exact h.1
      rw [moment1_add hf k.2, hneutral, add_zero]
    · have hneutral : moment0 k.1 = 0 := by
        have h := (poleKilled_iff_moments k.1).mp hk
        exact h.2
      rw [moment0_add hf k.2, hneutral, add_zero]
    · have hsum : (⟨f, hf⟩ : testSubmodule) + k = ⟨f + k.1,
          isTestFunction_add hf k.2⟩ := by
        apply Subtype.ext
        simp
      rw [hsum, Q_weilBilin]

/-- **Bounded below at the Weil coset iff the cross estimate**, under
neutral positivity. -/
theorem bddBelow_cosetSet_iff_weilCrossEstimate {f : ℝ → ℝ}
    (hf : IsTestFunction f) (hneutral : NeutralPositivity) :
    BddBelow (cosetSet (moment1 f) (moment0 f)) ↔ WeilCrossEstimate f := by
  rw [cosetSet_eq_coset_values hf]
  have hKpos : ∀ k ∈ poleKilledSubmodule,
      0 ≤ GppInfSchur.Q weilBilin k := by
    intro k hk
    rw [Q_weilBilin]
    have h := (poleKilled_iff_moments k.1).mp hk
    exact hneutral k.1 k.2 h.1 h.2
  rw [GppBoundedBelow.bddBelow_iff_cross_bound weilBilin_symm hKpos]
  constructor
  · rintro ⟨C, hC, hcross⟩
    refine ⟨C, hC, fun g hg h1 h0 => ?_⟩
    have hk : (⟨g, hg⟩ : testSubmodule) ∈ poleKilledSubmodule := by
      show PoleKilled g
      rw [poleKilled_iff_moments]
      exact ⟨h1, h0⟩
    have h := hcross ⟨g, hg⟩ hk
    rw [Q_weilBilin] at h
    have hbilin : weilBilin (⟨f, hf⟩ : testSubmodule) ⟨g, hg⟩
        = weilBilFun f g := rfl
    rwa [hbilin] at h
  · rintro ⟨C, hC, hcross⟩
    refine ⟨C, hC, fun k hk => ?_⟩
    have h := (poleKilled_iff_moments k.1).mp hk
    have h2 := hcross k.1 k.2 h.1 h.2
    rw [Q_weilBilin]
    have hbilin : weilBilin (⟨f, hf⟩ : testSubmodule) k
        = weilBilFun f k.1 := rfl
    rwa [hbilin]

end GppWeilCrossEstimate

end

#print axioms GppWeilCrossEstimate.cosetSet_eq_coset_values
#print axioms GppWeilCrossEstimate.bddBelow_cosetSet_iff_weilCrossEstimate
