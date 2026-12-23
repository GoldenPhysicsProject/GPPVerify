import Mathlib.Tactic
import GppVerify.StandardModel.GooglySheetExchange
import GppVerify.CelestialHolography.PSSTimeFlip
import GppVerify.CelestialHolography.PSSMellinDiag

/-!
# Googly `t`, the `d = 1` carrier as an instance of the conjugate-after-swap pattern

Third instance of `GppGooglySheetExchange.sheetExchange`, after the label carrier and the contact
screen. Carrier: the `d = 1` celestial state space of `PSSTimeFlip`. Scope: `d = 1`, where there is
no spin (`J = 0`); both reality classes of `GooglySheetExchange` coincide there, so this instance
does not discriminate them and does not settle the identity "sheet exchange = shadow" at `d = 2`
with helicity.

## What is proved

1. **Field level, the sheets are the two time orientations.** Profiles are
   `P = ℝ → (Fin 1 → ℝ) → ℂ`, with the pointwise conjugate `κ`. A state is
   `fieldOf (F₊, F₋) = Φ⁺_{F₊} + Φ⁻_{F₋}` (positive- and negative-frequency packets). The flip
   `Φ ↦ conj Φ` of `PSSTimeFlip` is the pattern:
   `flip (fieldOf p) = fieldOf (sheetExchange κ p)` (`flip_fieldOf`). The induced label map is
   `flip_wavePacketNeg`: the conjugate of a `t = −1` packet is the `t = +1` packet of the
   conjugate profile, the mirror of `PSSTimeFlip.flip_wavePacket`.
2. **One-sheet reduction to `conjL2`, exactly.** If an `L²((0,∞), dω)` element `f` represents the
   fibre `ω ↦ F ω w`, then `conjL2 f` represents the fibre of `κ F` (`oneSheet_reduction`). So on
   one sheet the profile conjugate `κ` is `conjL2`, and the sheet exchange on pairs of radial
   profiles is `sheetExchange conjL2` (`sheetExchange_conjL2_involutive`).
3. **The induced weight map, on the Mellin side.** Naturality along `mellinL2` carries
   `sheetExchange conjL2` to `sheetExchange (conjLp ∘ reflLI)` (`mellin_sheetExchange`), and
   `conjLp ∘ reflLI` is `g ↦ conj (g (−·))` almost everywhere (`conjLp_reflLI_ae`): on
   `Δ = ½ + iν` this is `Δ ↦ 1 − Δ`, the `d = 1` shadow, from `mellinL2_conjL2`.

## Scope and inputs

* `d = 1` only; no helicity; the contact-half ↔ chiral-weight dictionary and the identification of
  the two time orientations with the two contact halves remain external inputs.
* No zero of `ζ` and no statement about the Riemann Hypothesis enters.

The `d = 1` shadow theory is Daniel Toupin's; the celestial construction it specialises is
Pasterski–Shao, arXiv:1705.01027.
-/

open MeasureTheory Set Complex
open GppConformalPrimaryWavefunction GppPSSRadialPairing GppPSSTimeFlip GppMellinPlancherelL2
  GppPSSStateSpace
open GppGooglySheetExchange

namespace GppGooglySheetExchangePSS

/-- Profiles of `d = 1` packets. -/
abbrev Profile := ℝ → (Fin 1 → ℝ) → ℂ

/-- The pointwise conjugate of a profile. -/
def profileConj (F : Profile) : Profile := fun om w => (starRingEnd ℂ) (F om w)

theorem profileConj_profileConj (F : Profile) : profileConj (profileConj F) = F := by
  funext om w
  simp [profileConj]

/-- A state from a pair of profiles: the `t = +1` packet of the first plus the `t = −1` packet of
the second. -/
noncomputable def fieldOf (p : Profile × Profile) : Spacetime 1 → ℂ :=
  fun X => wavePacket p.1 X + wavePacketNeg p.2 X

/-- The conjugate of a `t = −1` packet is the `t = +1` packet of the conjugate profile. -/
theorem flip_wavePacketNeg (F : Profile) :
    GppPSSTimeFlip.flip (wavePacketNeg F) = wavePacket (profileConj F) := by
  have h : GppPSSTimeFlip.flip (wavePacket (profileConj F)) = wavePacketNeg (profileConj (profileConj F)) :=
    flip_wavePacket (profileConj F)
  rw [profileConj_profileConj] at h
  rw [← GppPSSTimeFlip.flip_flip (wavePacket (profileConj F)), h]

/-- **The flip is the pattern.** The antilinear flip of the `d = 1` state space, read on the
pair (`t = +1` profile, `t = −1` profile), swaps the two profiles and conjugates each. -/
theorem flip_fieldOf (p : Profile × Profile) :
    GppPSSTimeFlip.flip (fieldOf p) = fieldOf (sheetExchange profileConj p) := by
  obtain ⟨F, G⟩ := p
  funext X
  have h1 : (starRingEnd ℂ) (wavePacket F X) = wavePacketNeg (profileConj F) X :=
    congrFun (flip_wavePacket F) X
  have h2 : (starRingEnd ℂ) (wavePacketNeg G X) = wavePacket (profileConj G) X :=
    congrFun (flip_wavePacketNeg G) X
  have e : GppPSSTimeFlip.flip (fieldOf (F, G)) X =
      (starRingEnd ℂ) (wavePacket F X) + (starRingEnd ℂ) (wavePacketNeg G X) := by
    simp [GppPSSTimeFlip.flip, fieldOf]
  rw [e, h1, h2]
  simp only [fieldOf, sheetExchange]
  ring

/-- **One-sheet reduction to `conjL2`.** If `f ∈ L²((0,∞), dω)` represents the fibre
`ω ↦ F ω w`, then `conjL2 f` represents the fibre of the conjugate profile. -/
theorem oneSheet_reduction (f : Lp ℂ 2 μHalf) (F : Profile) (w : Fin 1 → ℝ)
    (h : (f : ℝ → ℂ) =ᵐ[μHalf] fun om => F om w) :
    (conjL2 f : ℝ → ℂ) =ᵐ[μHalf] fun om => profileConj F om w := by
  filter_upwards [conjL2_ae f, h] with x hx hh
  rw [hx, hh]
  rfl

/-- The sheet exchange of `conjL2` on pairs of radial profiles is an involution. -/
theorem sheetExchange_conjL2_involutive (p : Lp ℂ 2 μHalf × Lp ℂ 2 μHalf) :
    sheetExchange conjL2 (sheetExchange conjL2 p) = p :=
  sheetExchange_involutive conjL2_conjL2 p

/-- `conjLp ∘ reflLI` is `g ↦ conj (g (−·))` almost everywhere: the Mellin-side form of the flip. -/
theorem conjLp_reflLI_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLp (reflLI g) : ℝ → ℂ) =ᵐ[volume] fun ξ => (starRingEnd ℂ) ((g : ℝ → ℂ) (-ξ)) := by
  filter_upwards [conjLp_ae (reflLI g), reflLI_ae g] with x hx hh
  rw [hx, hh]

/-- **The induced weight map.** Along the Mellin transform, `sheetExchange conjL2` is
`sheetExchange (conjLp ∘ reflLI)`: swap the two sheets, reflect `ξ ↦ −ξ` and conjugate. -/
theorem mellin_sheetExchange (p : Lp ℂ 2 μHalf × Lp ℂ 2 μHalf) :
    Prod.map mellinL2 mellinL2 (sheetExchange conjL2 p) =
      sheetExchange (fun g => conjLp (reflLI g)) (Prod.map mellinL2 mellinL2 p) :=
  sheetExchange_natural (f := mellinL2) (fun f => mellinL2_conjL2 f) p

/-- **`d = 1` instance, packaged.** -/
theorem googly_t_pss_layer (p : Profile × Profile) (q : Lp ℂ 2 μHalf × Lp ℂ 2 μHalf) :
    GppPSSTimeFlip.flip (fieldOf p) = fieldOf (sheetExchange profileConj p) ∧
    sheetExchange conjL2 (sheetExchange conjL2 q) = q ∧
    Prod.map mellinL2 mellinL2 (sheetExchange conjL2 q) =
      sheetExchange (fun g => conjLp (reflLI g)) (Prod.map mellinL2 mellinL2 q) :=
  ⟨flip_fieldOf p, sheetExchange_conjL2_involutive q, mellin_sheetExchange q⟩

end GppGooglySheetExchangePSS

#print axioms GppGooglySheetExchangePSS.flip_wavePacketNeg
#print axioms GppGooglySheetExchangePSS.flip_fieldOf
#print axioms GppGooglySheetExchangePSS.oneSheet_reduction
#print axioms GppGooglySheetExchangePSS.conjLp_reflLI_ae
#print axioms GppGooglySheetExchangePSS.mellin_sheetExchange
#print axioms GppGooglySheetExchangePSS.googly_t_pss_layer
