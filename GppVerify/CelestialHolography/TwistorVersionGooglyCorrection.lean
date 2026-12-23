import Mathlib.Tactic
import GppVerify.CelestialHolography.TaggedAmbitwistorParity
import GppVerify.CelestialHolography.AmbitwistorContactExchange
import GppVerify.CelestialHolography.AmbitwistorContactNeutralCone
import GppVerify.CelestialHolography.AmbitwistorContactRaySlice
import GppVerify.CelestialHolography.CelestialShadowHelicity
import GppVerify.CelestialHolography.GooglyAntiunitaryExchange
import GppVerify.CelestialHolography.EinsteinChiralCurvatureBlocks

/-!
# The twistor-theory version, with the googly correction

Daniel Toupin's direction (2026-12-23): if the programme is not all in
twistor theory, build the twistor-theory version working with the googly
correction.

Audit finding this module answers: the geometric spine of GPPVerify is
already twistor algebra (tagged `PT`/`PT*` incidence, ambitwistor contact
exchange, neutral cone, ray slice, antiunitary SD/ASD exchange, chiral
curvature blocks), while the arithmetic side — `s = Δ` as a statement
about `ζ`, its zeros, the primes, and the `e_corr`/sewing operator — is
stated in celestial/Mellin/number-theoretic language only.  Of the
modules mentioning zeta zeros, none mentions twistor; of the sewing
modules, essentially none does.  This file is the translation layer: it
states the proved finite spine in twistor terms, with the googly
correction made explicit as a definition and proved as theorems.

The googly correction, in Daniel's labels: there are two of everything
and the only difference between the two is their parity.  One side is
`+ left +`, the other is `- right -`, each complete on its own side.
Both helicity sectors are projections of one nonchiral parent —
projective ambitwistor incidence `(Z, W) ∈ PT × PT*`, `Z·W = 0` — and
neither sector is generated from the other.  The operator exchanging the
sides is sheet exchange `𝔱`: boundary CPT where charge, parity and time
all exist, PT in the massless sector.  It is not Wigner's time reversal,
which preserves helicity within one sheet; `𝔱` flips helicity because it
exchanges the sheets.

Exact scope.  Everything proved here is finite-dimensional: tagged
incidence algebra, contact/Levi algebra on the flat screen, label
algebra on `(Δ, J)`, and the antiunitary exchange on `∧²ℂ⁴`.  Named
obstructions, not hidden: (i) no curved ambitwistor manifold, contact
bundle, or sky family as a geometric object exists in the tree yet, so
the sky–contact intertwiner remains a stated target, not a theorem;
(ii) the Penrose–Ward sheaf-cohomology identification of the label
sectors with nonlinear SD/ASD bundles is external (LeBrun; Witten;
Isenberg–Yasskin–Green) and is not reproved here; (iii) the strict
single-`PT` form of the googly problem is the remaining theorem —
what is proved is the nonchiral-parent form; (iv) the arithmetic content (`ζ`, zeros,
primes, `e_corr`) has no twistor statement in this file: the label
translation below is exact, and it is the bridge the arithmetic side
would have to cross, not a crossing already made.
-/

namespace GppTwistorVersionGooglyCorrection

open GppTaggedAmbitwistorParity
open GppAmbitwistorContactExchange
open GppAmbitwistorContactNeutralCone
open GppCelestialShadowHelicity
open GppGooglyAntiunitaryExchange

/-! ## 1. The two sectors, in Daniel's labels -/

/-- The two helicity sectors.  `plusLeftPlus` is the `+ left +` side,
carried by projective twistor space `PT`; `minusRightMinus` is the
`- right -` side, carried by the dual space `PT*`.  Neither is defined
from the other. -/
inductive Sector where
  | plusLeftPlus : Sector
  | minusRightMinus : Sector
  deriving DecidableEq, Repr

namespace Sector

/-- Sheet exchange `𝔱` on sectors: boundary CPT in the massive/charged
reading, PT in the massless sector.  It exchanges the sheets, hence
flips every parity label at once. -/
def sheetExchange : Sector → Sector
  | .plusLeftPlus => .minusRightMinus
  | .minusRightMinus => .plusLeftPlus

/-- `𝔱` is an involution: exchanging the sheets twice is the identity. -/
theorem sheetExchange_involutive (s : Sector) :
    sheetExchange (sheetExchange s) = s := by
  cases s <;> rfl

/-- No sector is fixed by `𝔱`: there is no self-dual side.  This is the
sector-level statement that distinguishes sheet exchange from Wigner's
time reversal, which acts within one sheet and preserves helicity. -/
theorem sheetExchange_no_fixed (s : Sector) :
    sheetExchange s ≠ s := by
  cases s <;> decide

/-- Parity sign of a sector: `+1` on the `+ left +` side, `-1` on the
`- right -` side. -/
def paritySign : Sector → ℤ
  | .plusLeftPlus => 1
  | .minusRightMinus => -1

/-- `𝔱` flips the parity sign. -/
theorem paritySign_sheetExchange (s : Sector) :
    paritySign (sheetExchange s) = -paritySign s := by
  cases s <;> rfl

/-- The two sectors are distinct: the googly partner is not the same
sector relabelled. -/
theorem sectors_distinct :
    Sector.plusLeftPlus ≠ Sector.minusRightMinus := by decide

end Sector

/-! ## 2. Twistor labels: `(Δ, J)` at `d = 2`, `s = Δ` at `d = 1` -/

/-- A twistor-side representation label: conformal dimension `Δ` on the
doubled (`d = 2`) ruler and helicity/spin label `J`.  The `+ left +`
sector carries `J > 0` graviton/gauge labels, the `- right -` sector
their negatives; the label itself is sector-neutral data. -/
structure TwistorLabel where
  delta : ℂ
  spin : ℂ

namespace TwistorLabel

/-- The googly correction on labels: shadow at `d = 2`,
`(Δ, J) ↦ (2 - Δ, -J)`.  Dimension reflects about the unitary line
`Re Δ = 1`; helicity flips sign. -/
def googlyCorrection (l : TwistorLabel) : TwistorLabel :=
  ⟨2 - l.delta, -l.spin⟩

/-- The correction is an involution on labels. -/
theorem googlyCorrection_involutive (l : TwistorLabel) :
    googlyCorrection (googlyCorrection l) = l := by
  cases l
  simp [googlyCorrection]

/-- Helicity flips: a `+2` graviton label goes to `-2`, a `+1` gauge
label to `-1`, at every dimension. -/
theorem spin_googlyCorrection (l : TwistorLabel) :
    (googlyCorrection l).spin = -l.spin := rfl

theorem graviton_plus_to_minus (Δ : ℂ) :
    (googlyCorrection ⟨Δ, 2⟩).spin = -2 := by
  simp [googlyCorrection]

theorem graviton_minus_to_plus (Δ : ℂ) :
    (googlyCorrection ⟨Δ, -2⟩).spin = 2 := by
  simp [googlyCorrection]

/-- On the principal series `Δ = 1 + iν` the corrected dimension is the
complex conjugate: shadow is conjugation on the unitary line, so the
googly partner of a unitary label is again unitary, with opposite
helicity. -/
theorem principal_series_correction (ν : ℝ) (J : ℂ) :
    googlyCorrection ⟨1 + Complex.I * ν, J⟩ =
      ⟨starRingEnd ℂ (1 + Complex.I * ν), -J⟩ := by
  simp [googlyCorrection]
  apply Complex.ext <;> simp <;> ring

/-- The `d = 1` reading: `s = Δ / 2`.  The same pole and the same zeros
are read on the undoubled ruler; only the ruler changes. -/
noncomputable def sOf (l : TwistorLabel) : ℂ := l.delta / 2

/-- Under the googly correction the `d = 1` label transforms as
`s ↦ 1 - s`: the shadow involution of the Riemann strip is the `d = 2`
twistor shadow read on the half ruler.  This is the exact label-level
bridge between `s = Δ` arithmetic and the twistor label; it asserts
nothing about `ζ` itself. -/
theorem sOf_googlyCorrection (l : TwistorLabel) :
    sOf (googlyCorrection l) = 1 - sOf l := by
  simp [sOf, googlyCorrection]
  ring

/-- Principal series at `d = 2` is the critical line at `d = 1`:
`Re Δ = 1` iff `Re s = 1 / 2`. -/
theorem principal_iff_critical (l : TwistorLabel) :
    l.delta.re = 1 ↔ (sOf l).re = 1 / 2 := by
  simp [sOf]
  constructor <;> intro h <;> linarith

/-- Translation to the celestial weight pair `(h, h̄)`: the twistor
label is the celestial label, `Δ = h + h̄`, `J = h - h̄`. -/
noncomputable def toWeights (l : TwistorLabel) : Weights :=
  Weights.ofDeltaSpin l.delta l.spin

/-- The googly correction on twistor labels is exactly the celestial
shadow on weights.  The two languages name one operator. -/
theorem toWeights_googlyCorrection (l : TwistorLabel) :
    toWeights (googlyCorrection l) = Weights.shadow (toWeights l) := by
  simp [toWeights, googlyCorrection, Weights.shadow_ofDeltaSpin]

end TwistorLabel

/-! ## 3. One nonchiral parent, two projections, neither generated
from the other -/

/-- The `+ left +` projection of the nonchiral parent: the `PT` factor
of an ambitwistor incidence pair. -/
def plusProjection (a : Ambitwistor) : Twistor := a.z

/-- The `- right -` projection: the `PT*` factor. -/
def minusProjection (a : Ambitwistor) : DualTwistor := a.w

/-- Sheet exchange swaps the projections and alters neither: the
exchanged pair lists the `- right -` factor first, with both
representatives unchanged.  Exchange is a re-reading of the parent, not
a construction of one sector from the other. -/
theorem exchange_swaps_projections (a : Ambitwistor) :
    (exchange a).w = minusProjection a ∧
    (exchange a).z = plusProjection a :=
  ⟨rfl, rfl⟩

/-- Sheet exchange is involutive on the parent itself. -/
theorem sheetExchange_parent_involutive (a : Ambitwistor) :
    exchangeBack (exchange a) = a :=
  exchangeBack_exchange a

/-- The `+ left +` projection is surjective: every twistor occurs as the
plus projection of a parent point.  The plus sector is complete on its
own side; it is not a shadow of the minus sector. -/
theorem plusProjection_surjective :
    Function.Surjective plusProjection := by
  intro z
  exact ⟨⟨z, ⟨(0, 0, 0, 0)⟩, by simp [pairing, GppTwistorAnnihilatorIncidence.pair4]⟩, rfl⟩

/-- The `- right -` projection is surjective: every dual twistor occurs
as the minus projection of a parent point.  The minus sector is
complete on its own side. -/
theorem minusProjection_surjective :
    Function.Surjective minusProjection := by
  intro w
  exact ⟨⟨⟨(0, 0, 0, 0)⟩, w, by simp [pairing, GppTwistorAnnihilatorIncidence.pair4]⟩, rfl⟩

/-- Neither projection determines the parent: one fixed plus projection
admits two distinct minus projections, both incident.  Concretely the
graph-line twistor of `fromGraphAnnihilator` pairs with both canonical
annihilator directions.  So the minus sector is not a function of the
plus sector — the googly partner is independent data carried by the
parent, which is exactly why one `PT` alone cannot supply it. -/
theorem minus_not_determined_by_plus :
    ∃ a b : Ambitwistor,
      plusProjection a = plusProjection b ∧
      minusProjection a ≠ minusProjection b := by
  refine ⟨fromGraphAnnihilator 0 0 0 0 1 0 1 0,
          fromGraphAnnihilator 0 0 0 0 1 0 0 1, rfl, ?_⟩
  intro h
  have h3 := congrArg (fun w : DualTwistor => w.val.2.2.1) h
  simp [minusProjection, fromGraphAnnihilator,
    GppIncidenceKernelGoogly.dualLineVector] at h3

/-- Symmetrically, the plus sector is not a function of the minus
sector. -/
theorem plus_not_determined_by_minus :
    ∃ a b : Ambitwistor,
      minusProjection a = minusProjection b ∧
      plusProjection a ≠ plusProjection b := by
  refine ⟨⟨⟨(1, 0, 0, 0)⟩, ⟨(0, 1, 0, 0)⟩, by
            simp [pairing, GppTwistorAnnihilatorIncidence.pair4]⟩,
          ⟨⟨(0, 0, 1, 0)⟩, ⟨(0, 1, 0, 0)⟩, by
            simp [pairing, GppTwistorAnnihilatorIncidence.pair4]⟩,
          rfl, ?_⟩
  intro h
  have h1 := congrArg (fun z : Twistor => z.val.1) h
  simp [plusProjection] at h1

/-! ## 4. The correction respects the contact geometry -/

/-- Sheet exchange negates the flat ambitwistor contact potential
`Θ = Z·dW - W·dZ` and therefore preserves the contact hyperplane
distribution: the googly correction is anti-contact, not
contact-breaking.  The parent geometry survives the exchange. -/
theorem correction_negates_contact_potential
    (z : Twistor) (w : DualTwistor) (dz : Twistor) (dw : DualTwistor) :
    exchangedPotential w z dw dz = -ambiPotential z w dz dw :=
  factor_exchange_negates_potential z w dz dw

/-- On the rank-four contact screen the correction is exchange of the
two Lagrangian halves; it preserves the neutral quadratic form, so the
contact-null cone `X·Y = 0` — the second-order incidence condition —
does not prefer either sector. -/
theorem correction_preserves_neutral_form (u : ContactVector) :
    neutralQ (exchangeHalves u) = neutralQ u :=
  neutralQ_exchangeHalves u

theorem correction_preserves_contact_null (u : ContactVector) :
    neutralQ u = 0 ↔ neutralQ (exchangeHalves u) = 0 :=
  contactNull_exchange_invariant u

/-- Both pure sector directions are contact-null: a purely `+ left +`
screen vector and a purely `- right -` screen vector each lie on the
neutral cone.  Each side is complete on its own side. -/
theorem pure_sectors_null (x y : ContactHalf) :
    neutralQ (x, (0, 0)) = 0 ∧ neutralQ ((0, 0), y) = 0 :=
  ⟨left_half_null x, right_half_null y⟩

/-- On a polarized ray slice the correction descends exactly to the
reciprocal reflection `(x, p) ↦ (p, x)` of the null-ray carrier: the
twistor correction and the ray/Wronskian reflection are one operation
read at two levels. -/
theorem correction_descends_to_ray_slice
    (e : ContactHalf) (u : GppEinsteinNullRaySL2Geometry.RayState) :
    exchangeHalves (GppAmbitwistorContactRaySlice.polarizedRaySlice e u) =
      GppAmbitwistorContactRaySlice.polarizedRaySlice e
        (GppEinsteinNullRaySL2Geometry.act2
          GppAmbitwistorGoldenPGL2Bridge.rayReciprocal u) :=
  GppAmbitwistorContactRaySlice.exchangeHalves_polarized_slice e u

/-! ## 5. The correction on modes: SD ↔ ASD -/

/-- The antiunitary form of the correction — conjugation composed with
orientation reversal — sends every self-dual mode on `∧²ℂ⁴` to an
anti-self-dual mode.  Conjugation alone would preserve the sectors
(the Hodge matrix is real); the orientation flip is the googly
correction proper. -/
theorem correction_selfDual_to_antiSelfDual
    {v : Fin 6 → ℂ} (hv : GppHolographicChain.hodgeStar.mulVec v = v) :
    GppHolographicChain.hodgeStar.mulVec (googlyExchange v) =
      (-1 : ℂ) • googlyExchange v :=
  googlyExchange_selfDual_to_antiSelfDual hv

/-- And back: anti-self-dual modes go to self-dual modes.  The
correction is a bijection between the sectors, not a projection onto
one of them. -/
theorem correction_antiSelfDual_to_selfDual
    {v : Fin 6 → ℂ}
    (hv : GppHolographicChain.hodgeStar.mulVec v = (-1 : ℂ) • v) :
    GppHolographicChain.hodgeStar.mulVec (googlyExchange v) =
      googlyExchange v :=
  googlyExchange_antiSelfDual_to_selfDual hv

/-- The correction is anti-linear and involutive on modes, and
preserves the Plücker quadric: decomposable bivectors — actual twistor
lines — stay decomposable.  The correction acts on the geometry, not
only on labels. -/
theorem correction_mode_package (v : Fin 6 → ℂ) (c : ℂ) :
    googlyExchange (googlyExchange v) = v ∧
    googlyExchange (c • v) = star c • googlyExchange v ∧
    (pluckerQuadric v = 0 → pluckerQuadric (googlyExchange v) = 0) :=
  ⟨googlyExchange_involutive v, googlyExchange_smul c v,
   fun hv => googlyExchange_preserves_plucker_quadric hv⟩

/-- Einstein block form survives the correction: orientation reversal
exchanges the two diagonal Weyl blocks and preserves the vanishing of
the mixed blocks, so a block-diagonal (Einstein) curvature datum stays
block-diagonal with sectors swapped. -/
theorem correction_preserves_einstein_blocks
    {K : Type*} [Zero K] (F : GppEinsteinChiralCurvatureBlocks.CurvatureBlocks K)
    (h : GppEinsteinChiralCurvatureBlocks.MixedBlocksVanish F) :
    GppEinsteinChiralCurvatureBlocks.MixedBlocksVanish
      (GppEinsteinChiralCurvatureBlocks.reverseRiemannHodgeOrientation F) :=
  (GppEinsteinChiralCurvatureBlocks.mixedBlocksVanish_reverseRiemannHodgeOrientation F).mpr h

/-! ## 6. The twistor version, assembled -/

/-- **The twistor version with the googly correction, finite form.**
One nonchiral parent (ambitwistor incidence in `PT × PT*`); two
complete sectors `+ left +` and `- right -`, each a surjective
projection of the parent, neither a function of the other; sheet
exchange `𝔱` involutive with no fixed sector, swapping the projections,
negating the contact potential while preserving the contact
distribution and the neutral cone, descending to `(x, p) ↦ (p, x)` on
ray slices; on labels `(Δ, J) ↦ (2 - Δ, -J)`, which is celestial shadow
and reads at `d = 1` as `s ↦ 1 - s`; on modes anti-linear, involutive,
SD ↔ ASD, Plücker-preserving.

This is the googly problem fixed in its nonchiral-parent form, at
finite-dimensional scope.  The strict single-`PT` form, the curved
sky–contact intertwiner, and the Penrose–Ward sheaf identification
remain named open/external, per the module header. -/
theorem twistor_version_googly_correction :
    (∀ s : Sector, Sector.sheetExchange (Sector.sheetExchange s) = s) ∧
    (∀ s : Sector, Sector.sheetExchange s ≠ s) ∧
    Function.Surjective plusProjection ∧
    Function.Surjective minusProjection ∧
    (∃ a b : Ambitwistor, plusProjection a = plusProjection b ∧
      minusProjection a ≠ minusProjection b) ∧
    (∀ a : Ambitwistor, exchangeBack (exchange a) = a) ∧
    (∀ l : TwistorLabel,
      TwistorLabel.googlyCorrection (TwistorLabel.googlyCorrection l) = l) ∧
    (∀ l : TwistorLabel,
      TwistorLabel.sOf (TwistorLabel.googlyCorrection l) =
        1 - TwistorLabel.sOf l) ∧
    (∀ u : ContactVector, neutralQ (exchangeHalves u) = neutralQ u) ∧
    (∀ v : Fin 6 → ℂ, googlyExchange (googlyExchange v) = v) :=
  ⟨Sector.sheetExchange_involutive, Sector.sheetExchange_no_fixed,
   plusProjection_surjective, minusProjection_surjective,
   minus_not_determined_by_plus, sheetExchange_parent_involutive,
   TwistorLabel.googlyCorrection_involutive,
   TwistorLabel.sOf_googlyCorrection,
   correction_preserves_neutral_form, googlyExchange_involutive⟩

end GppTwistorVersionGooglyCorrection

#print axioms GppTwistorVersionGooglyCorrection.Sector.sheetExchange_no_fixed
#print axioms GppTwistorVersionGooglyCorrection.TwistorLabel.sOf_googlyCorrection
#print axioms GppTwistorVersionGooglyCorrection.TwistorLabel.toWeights_googlyCorrection
#print axioms GppTwistorVersionGooglyCorrection.plusProjection_surjective
#print axioms GppTwistorVersionGooglyCorrection.minus_not_determined_by_plus
#print axioms GppTwistorVersionGooglyCorrection.plus_not_determined_by_minus
#print axioms GppTwistorVersionGooglyCorrection.twistor_version_googly_correction
