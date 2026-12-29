/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.PacketPairingWeilForm

/-!
# Pole-neutral reduction of arithmetic reflection positivity: exact scope

Daniel's word (2026-12-28) was to build the positive-extension joint proposed in
Claude's Week 31 strategy (§§4–5, item 1):

  `WeilNonneg (all f) ↔ WeilNonneg (f̂(±i/2) = 0) ∧ VacuumSign`,

with the pending joint `Weil ≥ 0` on pole-neutral bumps `⇔ e_corr(0; ·) ≤ 0`.
This module diffs that proposal against the tree's conventions firsthand and
formalizes exactly the part that is true, naming the part that is not supplied.

## Convention diff (Claude's `ĥ(r) = ∫ h(u) e^{iru} du` vs the tree)

* The tree's spectral transform is half-density centred
  (`GppMeyerSpectralWeil.spectralTransform`, `MeyerSpectralWeil.lean:54`):
  `Ψ_f(s) = ∫ f(u) e^{(s − 1/2)u} du`. Hence Claude's pole conditions
  `f̂(i/2) = ∫ f e^{−u/2} = 0` and `f̂(−i/2) = ∫ f e^{u/2} = 0` are exactly
  `Ψ_f(0) = 0` and `Ψ_f(1) = 0`, i.e. the tree's `GppPacketPairing.PoleKilled f`
  (`PacketPairingWeilForm.lean:79`). No sign or factor discrepancy.
* The tree's Weil form (`ArithmeticReflectionPositivity.lean:73`) is
  `weilForm g = poleTerm g + archimedeanTerm g − primeSide g` on
  `g = autocorr f`, and `poleTerm_autocorr` (`PacketPairingWeilForm.lean:53`)
  gives `poleTerm (autocorr f) = 2 Ψ_f(1) Ψ_f(0)`. On the pole-killed class the
  pole term vanishes (`poleTerm_autocorr_eq_zero`), so neutral Weil positivity
  is `archimedeanTerm − primeSide ≥ 0`, i.e. `eCorrZero f ≤ 0` for
  `eCorrZero f := primeSide (autocorr f) − archimedeanTerm (autocorr f)`
  (`poleNeutralWeilNonneg_iff_eCorrZero_nonpos`). That is the tree-convention
  form of the pending joint's right-hand side; note the tree's `ECorrWeight w`
  (`ECorrOperatorWeight.lean:51`) is a different, already-closed statement
  (equality of pairings at weight `w` on the window core), not this sign.

## What is proved here

* `arp_iff_poleNeutral_and_positiveExtension`:
  `ArithmeticReflectionPositivity ↔ PoleNeutralWeilNonneg ∧ PositiveExtensionJoint`,
  where `PositiveExtensionJoint` says every test function `f` admits a
  pole-killed test function `n` with `weilForm (autocorr n) ≤ weilForm (autocorr f)`.
  The forward direction is restriction plus the zero function; the reverse is
  the two-line domination argument. This isolates the joint exactly: neutral
  positivity reaches all `f` precisely through such a neutral representative
  below `f`.
* `radicalExtensionJoint_imp_positiveExtensionJoint`: the stronger radical form
  of the joint (a neutral representative with *equal* Weil value, as the
  finite congruence `GppPoleNeutralCongruence.congruence` produces in finite
  dimensions under its calibration hypotheses `⟨c, A⁻¹c⟩ = −2`,
  `⟨s, A⁻¹s⟩ = 2`, `⟨c, A⁻¹s⟩ = 0`) implies the domination joint.
* The finite falsifier `model_neutral_and_vacuum_sign_not_all_nonneg`: for the
  coordinate model `Q(x, y, z) = z² + 2xy` — `x = Ψ_f(1)`, `y = Ψ_f(0)` the two
  pole coordinates (so `2xy` is `poleTerm (autocorr f)`), `z` a neutral
  coordinate — neutral positivity (`x = y = 0`) and a positive vacuum diagonal
  (`Q(1, 1, 0) = 2 > 0`, the even direction `Ψ_f(1) = Ψ_f(0)`) together do
  **not** imply positivity for all coordinates: `Q(1, −1, 0) = −2`.

## The obstruction, named exactly

The pole quotient is two-dimensional and hyperbolic, not a one-dimensional
vacuum sign: `poleTerm (autocorr f) = 2 Ψ_f(1) Ψ_f(0)` takes both signs
(`pole_coordinate_form_indefinite`), with signature `(1+, 1−)` in the
even/odd coordinates (`GppTwoFacePoleSignature.pole_parity`). So Claude's
`VacuumSign` cannot be the sign of the pole term, and
`GppVacuumGlobalCompat.vacuum_sign_trivial` (`VacuumGlobalCompat.lean:511`)
does not supply it: that theorem forces sign *multipliers* `s₂ = s₃ = 1` for a
continuous vacuum `ψ` on `(0, ∞)`; it states no Weil-form inequality and no
cross-term vanishing. What is missing for the continuum reduction is exactly
`PositiveExtensionJoint` (or its radical strengthening): a neutral
representative at or below each `f`. In finite dimensions that representative
is `y = x − α A⁻¹c − β A⁻¹s` and needs the calibrations above plus
`A⁻¹c, A⁻¹s` in the form domain (`PoleNeutralCongruence.lean`, header caveat);
in the continuum those boundary vectors are the radical directions, and their
existence in (or approximability from) the test class, with the cross term
controlled, is the open joint. It is **not** proved or asserted here.

Unconditional. No `sorry`, no axioms beyond the standard three; the two named
premises (`PoleNeutralWeilNonneg`, `PositiveExtensionJoint`) are definitions,
not assertions.
-/

open GppArithmeticReflection GppArchimedeanFloor GppMeyerSpectralWeil
  GppPacketPairing GppWeilLadder
open scoped ContDiff

namespace GppPoleNeutralReduction

/-- **Pole-neutral Weil positivity**: the Weil form is nonnegative on
autocorrelations of pole-killed test functions (`Ψ_f(1) = Ψ_f(0) = 0`, i.e.
Claude's `f̂(±i/2) = 0` in the tree's half-density centering). -/
def PoleNeutralWeilNonneg : Prop :=
  ∀ f : ℝ → ℝ, IsTestFunction f → PoleKilled f → 0 ≤ weilForm (autocorr f)

/-- **`e_corr(0; f)` in the tree's sign convention**: prime side minus
archimedean term on the autocorrelation. On the pole-killed class,
`weilForm (autocorr f) = −eCorrZero f`, so neutral Weil positivity is
`eCorrZero f ≤ 0`. -/
noncomputable def eCorrZero (f : ℝ → ℝ) : ℝ :=
  primeSide (autocorr f) - archimedeanTerm (autocorr f)

/-- **The positive-extension joint** (named, not asserted): every test
function admits a pole-killed test function whose Weil value is at or below
its own. This is exactly the extension step from the neutral class to all
test functions. -/
def PositiveExtensionJoint : Prop :=
  ∀ f : ℝ → ℝ, IsTestFunction f →
    ∃ n : ℝ → ℝ, IsTestFunction n ∧ PoleKilled n ∧
      weilForm (autocorr n) ≤ weilForm (autocorr f)

/-- **The radical form of the joint** (named, not asserted): every test
function admits a pole-killed test function with *equal* Weil value, as the
finite-dimensional congruence produces under its calibration hypotheses. -/
def RadicalExtensionJoint : Prop :=
  ∀ f : ℝ → ℝ, IsTestFunction f →
    ∃ n : ℝ → ℝ, IsTestFunction n ∧ PoleKilled n ∧
      weilForm (autocorr n) = weilForm (autocorr f)

/-- On the pole-killed class the Weil form is archimedean minus prime:
the pole term is absent. -/
theorem weilForm_eq_arch_sub_prime_of_poleKilled {f : ℝ → ℝ}
    (hf : IsTestFunction f) (hk : PoleKilled f) :
    weilForm (autocorr f) =
      archimedeanTerm (autocorr f) - primeSide (autocorr f) := by
  unfold weilForm
  rw [poleTerm_autocorr_eq_zero hf hk, zero_add]

/-- On the pole-killed class the Weil form is `−eCorrZero f`. -/
theorem weilForm_eq_neg_eCorrZero_of_poleKilled {f : ℝ → ℝ}
    (hf : IsTestFunction f) (hk : PoleKilled f) :
    weilForm (autocorr f) = -eCorrZero f := by
  rw [weilForm_eq_arch_sub_prime_of_poleKilled hf hk]
  unfold eCorrZero
  ring

/-- **The pending joint, right-hand side**: pole-neutral Weil positivity is
exactly `e_corr(0; f) ≤ 0` on pole-killed test functions, in the tree's
conventions. -/
theorem poleNeutralWeilNonneg_iff_eCorrZero_nonpos :
    PoleNeutralWeilNonneg ↔
      ∀ f : ℝ → ℝ, IsTestFunction f → PoleKilled f → eCorrZero f ≤ 0 := by
  constructor
  · intro h f hf hk
    have := h f hf hk
    rw [weilForm_eq_neg_eCorrZero_of_poleKilled hf hk] at this
    linarith
  · intro h f hf hk
    rw [weilForm_eq_neg_eCorrZero_of_poleKilled hf hk]
    have := h f hf hk
    linarith

/-- The Weil value at the zero test function is zero. -/
theorem weilForm_autocorr_zero : weilForm (autocorr 0) = 0 := by
  have hauto : autocorr (0 : ℝ → ℝ) = 0 := by
    funext x
    simp [autocorr]
  rw [hauto]
  simp [weilForm, poleTerm, archimedeanTerm, archimedeanIntegrand, primeSide]

/-- The zero function is a pole-killed test function. -/
theorem isTestFunction_zero_poleKilled :
    IsTestFunction (0 : ℝ → ℝ) ∧ PoleKilled 0 := by
  refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_, ?_⟩
  · simp [spectralTransform]
  · simp [spectralTransform]

/-- **Forward direction**: arithmetic reflection positivity restricts to the
pole-neutral class. -/
theorem poleNeutral_of_arp (h : ArithmeticReflectionPositivity) :
    PoleNeutralWeilNonneg :=
  fun f hf _ => h f hf.1 hf.2

/-- Arithmetic reflection positivity supplies the extension joint, via the
zero function as neutral representative. -/
theorem positiveExtensionJoint_of_arp (h : ArithmeticReflectionPositivity) :
    PositiveExtensionJoint := by
  intro f hf
  refine ⟨0, isTestFunction_zero_poleKilled.1, isTestFunction_zero_poleKilled.2, ?_⟩
  rw [weilForm_autocorr_zero]
  exact h f hf.1 hf.2

/-- **Reverse direction**: neutral positivity plus the extension joint gives
positivity for every test function, by domination. -/
theorem arp_of_poleNeutral_of_positiveExtension
    (hN : PoleNeutralWeilNonneg) (hJ : PositiveExtensionJoint) :
    ArithmeticReflectionPositivity := by
  intro f hf hc
  obtain ⟨n, hn, hk, hle⟩ := hJ f ⟨hf, hc⟩
  exact le_trans (hN n hn hk) hle

/-- **The pole-neutral reduction, exact scope**:
`ArithmeticReflectionPositivity ↔ PoleNeutralWeilNonneg ∧ PositiveExtensionJoint`.
The joint is the whole content of the extension step; it is named here, not
proved. -/
theorem arp_iff_poleNeutral_and_positiveExtension :
    ArithmeticReflectionPositivity ↔
      PoleNeutralWeilNonneg ∧ PositiveExtensionJoint :=
  ⟨fun h => ⟨poleNeutral_of_arp h, positiveExtensionJoint_of_arp h⟩,
   fun h => arp_of_poleNeutral_of_positiveExtension h.1 h.2⟩

/-- The radical (equal-value) joint implies the domination joint. -/
theorem positiveExtensionJoint_of_radical (h : RadicalExtensionJoint) :
    PositiveExtensionJoint := by
  intro f hf
  obtain ⟨n, hn, hk, heq⟩ := h f hf
  exact ⟨n, hn, hk, le_of_eq heq⟩

/-- Neutral positivity plus the radical joint gives arithmetic reflection
positivity. -/
theorem arp_of_poleNeutral_of_radical
    (hN : PoleNeutralWeilNonneg) (hR : RadicalExtensionJoint) :
    ArithmeticReflectionPositivity :=
  arp_of_poleNeutral_of_positiveExtension hN (positiveExtensionJoint_of_radical hR)

/-! ### The falsifier: neutral positivity plus a vacuum sign is not enough

The pole coordinates are `x = Ψ_f(1)`, `y = Ψ_f(0)` with
`poleTerm (autocorr f) = 2xy` (`poleTerm_autocorr`). The coordinate model
below keeps exactly that term and a positive neutral coordinate; everything
else in the Weil form is set to its most favourable value. Even then,
neutral positivity and a positive vacuum (even, `x = y`) diagonal do not
imply positivity in the odd pole direction `x = −y`. Any valid reduction
must therefore control the cross term / supply the extension joint; a sign
alone cannot. -/

/-- The pole coordinate form `2xy` is indefinite: it takes both signs, so
there is no "vacuum sign" of the pole term itself. -/
theorem pole_coordinate_form_indefinite :
    (∃ x y : ℝ, 2 * x * y < 0) ∧ ∃ x y : ℝ, 0 < 2 * x * y :=
  ⟨⟨1, -1, by norm_num⟩, ⟨1, 1, by norm_num⟩⟩

/-- Coordinate model of the split: neutral coordinate `z`, pole coordinates
`x, y`, form `z² + 2xy`. -/
def modelQ (x y z : ℝ) : ℝ := z ^ 2 + 2 * x * y

/-- The model is positive on the neutral subspace `x = y = 0`. -/
theorem model_neutral_nonneg (z : ℝ) : 0 ≤ modelQ 0 0 z := by
  simp [modelQ, sq_nonneg]

/-- The model has a positive vacuum diagonal: the even pole direction
`x = y = 1` has value `2 > 0`. -/
theorem model_vacuum_sign : 0 < modelQ 1 1 0 := by
  norm_num [modelQ]

/-- But the model is negative in the odd pole direction `x = −y`. -/
theorem model_odd_pole_negative : modelQ 1 (-1) 0 < 0 := by
  norm_num [modelQ]

/-- **Falsifier for the naive split**: neutral positivity plus a positive
vacuum sign does not imply positivity for all coordinates. The missing
ingredient is cross-term control, i.e. the extension joint above. -/
theorem model_neutral_and_vacuum_sign_not_all_nonneg :
    (∀ z : ℝ, 0 ≤ modelQ 0 0 z) ∧ 0 < modelQ 1 1 0 ∧
      ¬ ∀ x y z : ℝ, 0 ≤ modelQ x y z := by
  refine ⟨model_neutral_nonneg, model_vacuum_sign, ?_⟩
  intro h
  have := h 1 (-1) 0
  rw [show modelQ 1 (-1) 0 = -2 by norm_num [modelQ]] at this
  norm_num at this

end GppPoleNeutralReduction

#print axioms GppPoleNeutralReduction.weilForm_eq_arch_sub_prime_of_poleKilled
#print axioms GppPoleNeutralReduction.poleNeutralWeilNonneg_iff_eCorrZero_nonpos
#print axioms GppPoleNeutralReduction.arp_iff_poleNeutral_and_positiveExtension
#print axioms GppPoleNeutralReduction.arp_of_poleNeutral_of_radical
#print axioms GppPoleNeutralReduction.model_neutral_and_vacuum_sign_not_all_nonneg
