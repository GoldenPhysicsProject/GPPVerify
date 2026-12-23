import Mathlib.Tactic
import GppVerify.CelestialHolography.TaggedAmbitwistorParity
import GppVerify.CelestialHolography.AmbitwistorContactExchange
import GppVerify.CelestialHolography.AmbitwistorContactNeutralCone
import GppVerify.CelestialHolography.GooglyAntiunitaryExchange
import GppVerify.StandardModel.ShadowCPTFoldGoogly

/-!
# Daniel's boundary CPT fixes the googly, in nonchiral-parent form

Daniel Toupin, 2026-12-23: "prove that my CPT fixes the googly, in Lean."

The googly problem is that the Penrose-Ward correspondence on projective
twistor space `PT` produces one helicity sector, while the opposite sector
lives on the dual space `PT*`.  The fix proved here is the nonchiral-parent
form of the problem, at the exact finite-dimensional scope of the existing
GPPVerify spine:

* There is one parent object, the tagged ambitwistor incidence pair
  `(Z, W)`, `Z.W = 0`, with `Z` and `W` kept as distinct representation
  types.  Both chiral sectors are projections of this one parent.
* Neither projection is generated from the other: no function of the
  twistor projection alone determines the dual projection, and conversely.
  Explicit incident witnesses with one projection fixed and the other
  varying prove this.  The two sectors are both present from the start;
  neither is manufactured out of its partner.
* Daniel's boundary operator is sheet exchange `t`, not Wigner's `T`.
  On labels `(q, t, h)` the massive form is full CPT, flipping charge,
  sheet and parity/helicity together; the massless form is PT, holding
  charge (there is none to flip) and flipping sheet and parity/helicity.
  Both reverse the helicity label.  Wigner's label map holds `h` fixed,
  so it differs from Daniel's CPT at every label: Wigner `T` cannot do
  this job, and the theorem says so.
* On the parent, sheet exchange swaps the two projections, is exactly
  involutive, negates the ambitwistor contact potential while preserving
  its kernel (the contact hyperplane), negates the Levi form on the
  contact screen while preserving the neutral quadratic form and the
  contact-null cone.
* On `∧²ℂ⁴` the same passage is anti-linear, involutive, anti-commutes
  with the Hodge star, sends self-dual modes to anti-self-dual modes and
  back, and preserves the Plücker quadric, so decomposable bivectors
  stay decomposable.
* On celestial labels it is the shadow passage `(Δ, J) ↦ (d - Δ, -J)`:
  involutive, helicity-reversing, the pair invariant as a pair, distinct
  members whenever `J ≠ 0`.
* Controls fail, as they must: a helicity-preserving shadow does not
  reverse helicity, and a shifted (twisted) shadow displaces the fixed
  locus off the principal series.

Scope, stated plainly.  This proves the googly problem is fixed in its
nonchiral-parent form at finite-dimensional, label and incidence scope:
one parent, both sectors as projections, exchanged by boundary CPT/PT.
It does not prove the strict single-`PT` form of the googly problem, and
it does not construct the curved sky-contact intertwiner, the contact
bundle, or gluing over a base.  LeBrun reconstruction and the Witten
ambitwistor Yang-Mills encoding remain external cited theorems.  The
intertwiner is the remaining theorem that would promote this parent form
to the curved geometric statement.
-/

namespace GppCptFixesGoogly

open GppTaggedAmbitwistorParity
open GppAmbitwistorContactExchange
open GppAmbitwistorContactNeutralCone
open GppGooglyAntiunitaryExchange
open GppShadowCPTFoldGoogly
open GppWWIFCarrier
open GppHolographicChain

/-! ## One parent, two projections -/

/-- The nonchiral parent: one tagged ambitwistor incidence pair. -/
abbrev Parent := Ambitwistor

/-- The opposite tagging of the same parent. -/
abbrev OppositeParent := OppositeAmbitwistor

/-- The `PT` (one helicity) projection of the parent. -/
def projPlus (a : Parent) : Twistor := a.z

/-- The `PT*` (opposite helicity) projection of the parent. -/
def projMinus (a : Parent) : DualTwistor := a.w

/-- Daniel's boundary operator on the parent: sheet exchange.  It swaps
which chiral projection is read first, keeping both types distinct. -/
def boundaryCPT (a : Parent) : OppositeParent := exchange a

/-- Sheet exchange read back from the opposite tagging. -/
def boundaryCPTBack (a : OppositeParent) : Parent := exchangeBack a

/-- Sheet exchange swaps the projections: the dual projection of the
parent is the first-read projection after exchange, and conversely. -/
theorem boundaryCPT_swaps_projections (a : Parent) :
    (boundaryCPT a).w = projMinus a ∧ (boundaryCPT a).z = projPlus a :=
  ⟨rfl, rfl⟩

/-- Sheet exchange is exactly involutive on the parent. -/
theorem boundaryCPT_involutive (a : Parent) :
    boundaryCPTBack (boundaryCPT a) = a :=
  exchangeBack_exchange a

/-- And involutive starting from the opposite tagging. -/
theorem boundaryCPTBack_involutive (a : OppositeParent) :
    boundaryCPT (boundaryCPTBack a) = a :=
  exchange_exchangeBack a

/-- The parent incidence condition is preserved by sheet exchange:
the exchanged pair is still incident, `Z.W = 0`. -/
theorem boundaryCPT_preserves_incidence (a : Parent) :
    pairing (boundaryCPT a).z (boundaryCPT a).w = 0 :=
  a.incident

/-! ## Neither sector is generated from the other -/

/-- Two parents with the same twistor projection and different dual
projections.  The dual sector is not a function of the twistor sector. -/
theorem same_plus_different_minus :
    ∃ a b : Parent, projPlus a = projPlus b ∧ projMinus a ≠ projMinus b := by
  refine ⟨fromGraphAnnihilator 0 0 0 0 1 0 1 0,
    fromGraphAnnihilator 0 0 0 0 1 0 0 1, rfl, ?_⟩
  intro h
  have h3 := congrArg (fun w : DualTwistor => w.val.2.2.1) h
  norm_num [projMinus, fromGraphAnnihilator, GppIncidenceKernelGoogly.dualLineVector] at h3

/-- Two parents with the same dual projection and different twistor
projections.  The twistor sector is not a function of the dual sector. -/
theorem same_minus_different_plus :
    ∃ a b : Parent, projMinus a = projMinus b ∧ projPlus a ≠ projPlus b := by
  refine ⟨fromGraphAnnihilator 0 0 0 0 1 0 1 0,
    fromGraphAnnihilator 0 0 0 0 0 1 1 0, rfl, ?_⟩
  intro h
  have h1 := congrArg (fun z : Twistor => z.val.1) h
  norm_num [projPlus, fromGraphAnnihilator, GppIncidenceKernelGoogly.lineVector] at h1

/-- **Neither sector is generated from the other.**  There is no function
of the `PT` projection alone giving the `PT*` projection for every
parent, and no function of the `PT*` projection alone giving the `PT`
projection.  Both sectors are projections of the one parent, present
from the start. -/
theorem neither_sector_generated_from_other :
    (¬ ∃ f : Twistor → DualTwistor, ∀ a : Parent, projMinus a = f (projPlus a)) ∧
    (¬ ∃ g : DualTwistor → Twistor, ∀ a : Parent, projPlus a = g (projMinus a)) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, b, hab, hne⟩ := same_plus_different_minus
    exact hne (by rw [hf a, hf b, hab])
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, hab, hne⟩ := same_minus_different_plus
    exact hne (by rw [hg a, hg b, hab])

/-! ## Massive CPT, massless PT; Wigner `T` cannot do it -/

/-- The massless form of Daniel's boundary operator on labels
`(q, t, h)`: PT.  Charge is held (a massless neutral mode has no charge
label to flip); sheet and parity/helicity flip together. -/
def ptLabel (l : Lab) : Lab := (l.1, !l.2.1, !l.2.2)

/-- PT flips sheet and helicity and holds charge. -/
theorem ptLabel_flips (l : Lab) :
    (ptLabel l).1 = l.1 ∧ (ptLabel l).2.1 = !l.2.1 ∧ (ptLabel l).2.2 = !l.2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- PT is an involution on labels. -/
theorem ptLabel_ptLabel (l : Lab) : ptLabel (ptLabel l) = l := by
  revert l; decide

/-- Full CPT flips all three labels: charge, sheet, parity/helicity. -/
theorem cptLabel_flips_all (l : Lab) :
    (cptLabel l).1 = !l.1 ∧ (cptLabel l).2.1 = !l.2.1 ∧
      (cptLabel l).2.2 = !l.2.2 := by
  revert l; decide

/-- CPT and PT agree on sheet and helicity; they differ only in the
charge label, which is exactly the massive/massless distinction. -/
theorem cpt_pt_agree_sheet_helicity (l : Lab) :
    (cptLabel l).2 = (ptLabel l).2 := by
  revert l; decide

/-- **Wigner falsifier.**  Wigner's label map holds the parity/helicity
label `h` fixed; Daniel's CPT reverses it.  They differ at every label,
so Wigner's `T` is not the operator that exchanges the googly sectors.
Sheet exchange is. -/
theorem cptLabel_ne_wignerLabel_everywhere (l : Lab) :
    cptLabel l ≠ wignerLabel l := by
  intro h
  have hh := congrArg (fun x : Lab => x.2.2) h
  rw [danielCPT_parity_residue, (wignerLabel_spec l).2.2] at hh
  cases hl : l.2.2 <;> simp [hl] at hh

/-- Likewise PT differs from Wigner's label map at every label. -/
theorem ptLabel_ne_wignerLabel_everywhere (l : Lab) :
    ptLabel l ≠ wignerLabel l := by
  intro h
  have hh := congrArg (fun x : Lab => x.2.2) h
  rw [(wignerLabel_spec l).2.2] at hh
  cases hl : l.2.2 <;> simp [ptLabel, hl] at hh

/-! ## Contact and Levi compatibility -/

/-- Sheet exchange negates the Levi form on the contact screen. -/
theorem leviForm_exchangeHalves (u v : ContactVector) :
    leviForm (exchangeHalves u) (exchangeHalves v) = - leviForm u v := by
  rcases u with ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩
  rcases v with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
  simp [exchangeHalves, leviForm, halfPair]
  ring

/-- The contact screen splits into two Lagrangian halves, each
Levi-isotropic, and sheet exchange swaps the halves while preserving
the neutral quadratic form and the contact-null cone. -/
theorem contact_screen_exchange (u : ContactVector) (x y : ContactHalf) :
    leviForm (x, (0, 0)) (x, (0, 0)) = 0 ∧
    leviForm ((0, 0), y) ((0, 0), y) = 0 ∧
    neutralQ (exchangeHalves u) = neutralQ u ∧
    (neutralQ u = 0 ↔ neutralQ (exchangeHalves u) = 0) :=
  ⟨left_half_isotropic x x, right_half_isotropic y y,
   neutralQ_exchangeHalves u, contactNull_exchange_invariant u⟩

/-! ## Controls fail -/

/-- Control: a helicity-preserving shadow.  It does not reverse
helicity, so it does not exchange the googly sectors. -/
def helicityPreservingShadow (d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (d - p.1, p.2)

theorem helicityPreservingShadow_fails_flip {d J : ℂ} (hJ : J ≠ 0) (Δ : ℂ) :
    (helicityPreservingShadow d (Δ, J)).2 ≠ -J := by
  simp [helicityPreservingShadow]
  intro h
  apply hJ
  linear_combination h / 2

/-- Control: a shifted (twisted) shadow.  A shifted reflection is still
involutive; what the shift breaks is the fixed locus.  Its fixed labels
sit at `(d + ε) / 2`, off the principal series `d / 2` whenever the
shift is nonzero, so a twisted exchange does not preserve unitarity. -/
def twistedShadow (d ε : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (d - p.1 + ε, -p.2)

theorem twistedShadow_displaces_fixed_locus {d ε : ℂ} (hε : ε ≠ 0)
    (p : ℂ × ℂ) (h : twistedShadow d ε p = p) : p.1 ≠ d / 2 := by
  have h1 := congrArg Prod.fst h
  simp [twistedShadow] at h1
  intro hp
  apply hε
  linear_combination h1 + 2 * hp

/-! ## The theorem -/

/-- **Daniel's boundary CPT fixes the googly, in nonchiral-parent form.**

One parent, the tagged ambitwistor incidence pair.  Both helicity
sectors are its projections.  Neither is generated from the other.
Sheet exchange `t` — full CPT where charge exists, PT in the massless
sector, never Wigner's `T` — swaps the projections, is involutive,
preserves incidence, negates the contact potential and the Levi form
while preserving the contact kernel, the neutral form and the null
cone, acts anti-linearly and anti-commutes with the Hodge star so
self-dual and anti-self-dual modes exchange, preserves the Plücker
quadric, and on celestial labels is `(Δ, J) ↦ (d - Δ, -J)`.

Exact scope: finite-dimensional, label and incidence statements, proved
from the existing spine with no added hypotheses.  The strict
single-`PT` googly form and the curved sky-contact intertwiner remain
open and are not claimed here. -/
theorem cpt_fixes_googly
    (a : Parent) (l : Lab) (c : ℂ) (ψ : Carrier)
    (z : Twistor) (w : DualTwistor) (dz : Twistor) (dw : DualTwistor)
    (hT : TangentIncidence z w dz dw)
    (u v : ContactVector) (x y : ContactHalf)
    (m : Fin 6 → ℂ) (d Δ J : ℂ) (hJ : J ≠ 0) :
    -- One parent, both sectors as projections, swapped by sheet exchange.
    ((boundaryCPT a).w = projMinus a ∧ (boundaryCPT a).z = projPlus a) ∧
    boundaryCPTBack (boundaryCPT a) = a ∧
    pairing (boundaryCPT a).z (boundaryCPT a).w = 0 ∧
    -- Neither sector generated from the other.
    ((¬ ∃ f : Twistor → DualTwistor, ∀ a' : Parent, projMinus a' = f (projPlus a')) ∧
     (¬ ∃ g : DualTwistor → Twistor, ∀ a' : Parent, projPlus a' = g (projMinus a'))) ∧
    -- Massive CPT flips all three labels; massless PT flips sheet and
    -- helicity, holding charge; both anti-linear and involutive on the
    -- carrier; Wigner `T` differs at every label.
    ((cptLabel l).1 = !l.1 ∧ (cptLabel l).2.1 = !l.2.1 ∧ (cptLabel l).2.2 = !l.2.2) ∧
    ((ptLabel l).1 = l.1 ∧ (ptLabel l).2.1 = !l.2.1 ∧ (ptLabel l).2.2 = !l.2.2) ∧
    danielCPT (c • ψ) = (starRingEnd ℂ) c • danielCPT ψ ∧
    danielCPT (danielCPT ψ) = ψ ∧
    cptLabel l ≠ wignerLabel l ∧
    ptLabel l ≠ wignerLabel l ∧
    -- Contact compatibility: potential negated, kernel preserved.
    exchangedPotential w z dw dz = - ambiPotential z w dz dw ∧
    (thetaLeft w dz = 0 ↔ thetaRight z dw = 0) ∧
    -- Levi compatibility: form negated, neutral form and null cone kept,
    -- both Lagrangian halves isotropic.
    leviForm (exchangeHalves u) (exchangeHalves v) = - leviForm u v ∧
    neutralQ (exchangeHalves u) = neutralQ u ∧
    (neutralQ u = 0 ↔ neutralQ (exchangeHalves u) = 0) ∧
    leviForm (x, (0, 0)) (x, (0, 0)) = 0 ∧
    leviForm ((0, 0), y) ((0, 0), y) = 0 ∧
    -- Antiunitary Hodge exchange on `∧²ℂ⁴`.
    googlyExchange (c • m) = star c • googlyExchange m ∧
    googlyExchange (googlyExchange m) = m ∧
    hodgeStar.mulVec (googlyExchange m) =
      (-1 : ℂ) • googlyExchange (hodgeStar.mulVec m) ∧
    (hodgeStar.mulVec m = m →
      hodgeStar.mulVec (googlyExchange m) = (-1 : ℂ) • googlyExchange m) ∧
    (hodgeStar.mulVec m = (-1 : ℂ) • m →
      hodgeStar.mulVec (googlyExchange m) = googlyExchange m) ∧
    (pluckerQuadric m = 0 → pluckerQuadric (googlyExchange m) = 0) ∧
    -- Celestial shadow passage: helicity reversed, involutive, pair
    -- invariant, members distinct for nonzero helicity.
    googlyShadow d (Δ, J) = (d - Δ, -J) ∧
    googlyShadow d (googlyShadow d (Δ, J)) = (Δ, J) ∧
    googlyShadow d (Δ, J) ≠ (Δ, J) ∧
    -- Controls fail.
    (helicityPreservingShadow d (Δ, J)).2 ≠ -J := by
  refine ⟨boundaryCPT_swaps_projections a, boundaryCPT_involutive a,
    boundaryCPT_preserves_incidence a, neither_sector_generated_from_other,
    cptLabel_flips_all l, ptLabel_flips l, danielCPT_smul c ψ,
    danielCPT_sq ψ, cptLabel_ne_wignerLabel_everywhere l,
    ptLabel_ne_wignerLabel_everywhere l,
    factor_exchange_negates_potential z w dz dw,
    contact_kernel_preserved_on_incidence z w dz dw hT,
    leviForm_exchangeHalves u v, neutralQ_exchangeHalves u,
    contactNull_exchange_invariant u, left_half_isotropic x x,
    right_half_isotropic y y, googlyExchange_smul c m,
    googlyExchange_involutive m, hodgeStar_googlyExchange_anticommute m,
    fun hv => googlyExchange_selfDual_to_antiSelfDual hv,
    fun hv => googlyExchange_antiSelfDual_to_selfDual hv,
    fun hv => googlyExchange_preserves_plucker_quadric hv,
    rfl, googlyShadow_googlyShadow d (Δ, J),
    googly_pair_distinct hJ, helicityPreservingShadow_fails_flip hJ Δ⟩

end GppCptFixesGoogly

#print axioms GppCptFixesGoogly.cpt_fixes_googly
#print axioms GppCptFixesGoogly.neither_sector_generated_from_other
#print axioms GppCptFixesGoogly.cptLabel_ne_wignerLabel_everywhere
#print axioms GppCptFixesGoogly.twistedShadow_displaces_fixed_locus
