import GppVerify.CelestialHolography.PSSDilation
import GppVerify.CelestialHolography.PSSStateSpace
import Mathlib.Analysis.Calculus.Deriv.Star


/-!
# The shadow fold at `d = 1`: the antilinear flip of the microscopic time sign

The `d = 1` celestial state space carries two time orientations: a positive-frequency packet
`Φ_F(X) = ∫ F(ω, w) e^{+iω q(w)·X}` (`t = +1`) and the packet of the conjugate profile on the
negative-frequency waves (`t = −1`). The fold exchanging them is complex conjugation, which is
antilinear. Here `t` is the **microscopic orientation sign** (the time copy a phase runs on); it is not
the thermodynamic arrow.

* `flip`, `flip_flip`: the conjugate field; an involution.
* `deriv_conj`, `timeDeriv_flip`: the time derivative commutes with conjugation.
* `kgPairing_flip`: **the conjugate copy has the opposite pairing**,
  `(Φ̄₁, Φ̄₂) = −conj (Φ₁, Φ₂)`, for arbitrary fields.
* `wavePacketNeg`, `flip_wavePacket`: the conjugate of a `t = +1` packet is the `t = −1` packet of the
  conjugate profile.
* `kgPairing_flip_packet`: for profiles with the hypotheses of `PSSPacketPlancherelOne`,
  `(Φ̄_F, Φ̄_G) = −(2π)² ∫∫ G · conj F`: negative-definite on the conjugate copy, the relative sign of
  the two orientations.
* `conjL2`, `conjL2_conjL2`, `conjL2_dilL2`: on the radial space `L²((0,∞), dω)` the flip is an
  antiunitary involution that commutes with the unitary dilation group of `PSSStateSpace`.

Because the dilations are real (`λ^{-1/2}`) the flip commutes with them; under the Mellin transform,
where `U_λ` is multiplication by a phase `e^{2πiξ log λ}`, an antilinear operator commuting with `U_λ`
must reflect `ξ ↦ −ξ`, which on `Δ = ½ + iν` is `Δ ↦ 1 − Δ`. The explicit Mellin-side statement is the
next module (the Mellin diagonalisation of `U_λ`).

The `d = 1` shadow theory is Daniel Toupin's; the celestial construction it specialises is
Pasterski–Shao, arXiv:1705.01027.

Status: all statements **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/`. The identification with any arithmetic object is a separate, open
statement. No `sorry`, no axiom.
-/

open MeasureTheory Set Complex
open scoped ContDiff
open GppConformalPrimaryWavefunction GppKleinGordonPairing GppPSSRadialPairing

namespace GppPSSTimeFlip

theorem deriv_conj (f : ℝ → ℂ) (t : ℝ) :
    deriv (fun s : ℝ => (starRingEnd ℂ) (f s)) t = (starRingEnd ℂ) (deriv f t) :=
  deriv.star (f := f) (x := t)

/-- The conjugate field: the other time copy. -/
def flip {d : ℕ} (Φ : Spacetime d → ℂ) : Spacetime d → ℂ := fun X => (starRingEnd ℂ) (Φ X)

theorem timeDeriv_flip {d : ℕ} (Φ : Spacetime d → ℂ) (t : ℝ) (x : Fin (d + 1) → ℝ) :
    timeDeriv (flip Φ) t x = (starRingEnd ℂ) (timeDeriv Φ t x) :=
  deriv_conj (fun s => Φ (slicePoint s x)) t

/-- **The conjugate copy has the opposite sign.** `(Φ̄₁, Φ̄₂) = −conj (Φ₁, Φ₂)`. -/
theorem kgPairing_flip {d : ℕ} (t : ℝ) (Φ₁ Φ₂ : Spacetime d → ℂ) :
    kgPairing t (flip Φ₁) (flip Φ₂) = -(starRingEnd ℂ) (kgPairing t Φ₁ Φ₂) := by
  unfold kgPairing
  have h : ∀ x, kgDensity t (flip Φ₁) (flip Φ₂) x = (starRingEnd ℂ) (kgDensity t Φ₁ Φ₂ x) := by
    intro x
    unfold kgDensity
    rw [timeDeriv_flip, timeDeriv_flip]
    simp only [flip, map_sub, map_mul, Complex.conj_conj]
  simp_rw [h]
  rw [integral_conj, map_mul, map_neg, Complex.conj_I]
  ring

theorem flip_flip {d : ℕ} (Φ : Spacetime d → ℂ) : flip (flip Φ) = Φ := by
  funext X; simp [flip]


/-- The `t = −1` copy of a plane-wave packet: the same profile on the negative-frequency waves,
`Φ⁻_F(X) = ∫_{ω>0} ∫ F(ω, w) e^{−iω q(w)·X} dw dω`. -/
noncomputable def wavePacketNeg (F : ℝ → (Fin 1 → ℝ) → ℂ) (X : Spacetime 1) : ℂ :=
  ∫ om in Ioi (0 : ℝ), ∫ w : Fin 1 → ℝ,
    F om w * cexp (-(I * (om : ℂ) * (mink (nullVec w) X : ℝ)))

/-- **The conjugate of a `t = +1` packet is the `t = −1` packet of the conjugate profile.** -/
theorem flip_wavePacket (F : ℝ → (Fin 1 → ℝ) → ℂ) :
    flip (wavePacket F) = wavePacketNeg (fun om w => (starRingEnd ℂ) (F om w)) := by
  funext X
  unfold flip wavePacket wavePacketNeg
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun om _ => ?_)
  simp only
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

/-- **The `t = −1` sector of the `d = 1` state space has the opposite pairing.** For packets with the
hypotheses of `PSSPacketPlancherel`, `(Φ̄_F, Φ̄_G) = −(2π)² ∫∫ G · conj F` — the Klein–Gordon pairing is
negative-definite on the conjugate copy, the relative sign of the two time orientations. -/
theorem kgPairing_flip_packet {F G : ℝ → (Fin 1 → ℝ) → ℂ}
    (hsF : ContDiff ℝ ∞ (Function.uncurry F)) (hsG : ContDiff ℝ ∞ (Function.uncurry G))
    (hcF : HasCompactSupport (Function.uncurry F)) (hcG : HasCompactSupport (Function.uncurry G))
    (htF : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ)
    (htG : tsupport (Function.uncurry G) ⊆ Ioi 0 ×ˢ univ) (t : ℝ) :
    kgPairing t (flip (wavePacket F)) (flip (wavePacket G)) =
      -((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * GppPSSDilation.profPair G F) := by
  rw [kgPairing_flip, GppPSSDilation.kgPairing_eq_profPair hsF hsG hcF hcG htF htG t]
  congr 1
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  unfold GppPSSDilation.profPair
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun om _ => ?_)
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [map_mul, Complex.conj_conj]
  ring


section Radial

open GppMellinPlancherelL2 GppPSSStateSpace

theorem memLp_conj_half (f : Lp ℂ 2 μHalf) :
    MemLp (fun x => (starRingEnd ℂ) ((f : ℝ → ℂ) x)) 2 μHalf :=
  (Lp.memLp f).star

/-- **The antiunitary flip `f ↦ f̄` of the radial space `L²((0,∞), dω)`.** -/
noncomputable def conjL2 : Lp ℂ 2 μHalf →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 μHalf where
  toFun f := (memLp_conj_half f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [Pi.add_apply, hx, map_add]
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul, map_mul]
  norm_map' f := by
    show ‖(memLp_conj_half f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_conj_half f).aestronglyMeasurable
      (Lp.memLp f).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp

theorem conjL2_ae (f : Lp ℂ 2 μHalf) :
    (conjL2 f : ℝ → ℂ) =ᵐ[μHalf] fun x => (starRingEnd ℂ) ((f : ℝ → ℂ) x) :=
  MemLp.coeFn_toLp (memLp_conj_half f)

theorem conjL2_conjL2 (f : Lp ℂ 2 μHalf) : conjL2 (conjL2 f) = f := by
  refine Lp.ext ((conjL2_ae (conjL2 f)).trans ?_)
  filter_upwards [conjL2_ae f] with x hx
  simp [hx]

/-- **The time flip commutes with the dilations**: the dilation factor `λ^{-1/2}` is real. -/
theorem conjL2_dilL2 {l : ℝ} (hl : 0 < l) (f : Lp ℂ 2 μHalf) :
    conjL2 (dilL2 l f) = dilL2 l (conjL2 f) := by
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => x / l) μHalf μHalf := by
    have hm : Measurable (fun x : ℝ => x / l) := measurable_id.div_const l
    refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
    have hs0' : volume (s ∩ Ioi 0) = 0 := by
      rwa [Measure.restrict_apply hs] at hs0
    have hpre : (fun x : ℝ => x / l) ⁻¹' s ∩ Ioi 0 = (fun x : ℝ => x * l⁻¹) ⁻¹' (s ∩ Ioi 0) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, div_eq_mul_inv]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, mul_pos h2 (inv_pos.mpr hl)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, pos_of_mul_pos_left h2 (inv_pos.mpr hl).le⟩
    rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero hl.ne'), hs0']
    simp
  have h1 := dilL2_ae hl f
  have h2 := dilL2_ae hl (conjL2 f)
  have h3 : (fun x => ((conjL2 f : Lp ℂ 2 μHalf) : ℝ → ℂ) (x / l)) =ᵐ[μHalf]
      fun x => (starRingEnd ℂ) ((f : ℝ → ℂ) (x / l)) := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp hq (conjL2_ae f)
  refine Lp.ext ?_
  filter_upwards [conjL2_ae (dilL2 l f), h1, h2, h3] with x a b c d
  rw [a, b, c, d]
  simp [map_mul, Complex.conj_ofReal]

end Radial

end GppPSSTimeFlip

#print axioms GppPSSTimeFlip.kgPairing_flip
#print axioms GppPSSTimeFlip.flip_wavePacket
#print axioms GppPSSTimeFlip.kgPairing_flip_packet
#print axioms GppPSSTimeFlip.conjL2_conjL2
#print axioms GppPSSTimeFlip.conjL2_dilL2
