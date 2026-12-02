import GppVerify.CelestialHolography.PSSPacketPlancherelOne
import Mathlib.MeasureTheory.Integral.IntegralEqImproper


/-!
# Dilation of the `d = 1` packet space: covariance and unitarity

The `d = 1` celestial state space (PSS File 3, `PSSPacketPlancherelOne`): plane-wave packets with
smooth profiles `F(ω, w)` compactly supported in `{ω > 0}`, with the Klein–Gordon pairing equal to
`(2π)²` times the profile inner product `profPair F G = ∫_{ω>0} ∫ F · conj G dw dω`.

The spacetime dilation `X ↦ λX` acts on profiles by `F_λ(ω, w) = λ⁻¹ F(ω/λ, w)`.

* `wavePacket_dilProfile`: `Φ_{F_λ}(X) = Φ_F(λ X)` — the dilation of a packet is the packet of the
  dilated profile (an exact change of variables in `ω`).
* `dilProfile_one`, `dilProfile_mul`: the group law.
* `profPair_dilProfile`, `kgPairing_dilProfile`: the profile inner product and the Klein–Gordon
  pairing scale by `λ⁻¹`.
* `unitaryDil`, `profPair_unitaryDil`: with the normalisation `U_λ = √λ · (F ↦ F_λ)` the dilation
  preserves the profile inner product: the dilation action on the `d = 1` state space is unitary.

The `d = 1` shadow theory (shadow `Δ ↦ 1 − Δ`, principal series `Re Δ = 1/2`) is Daniel Toupin's; the
celestial construction it specialises is Pasterski–Shao, arXiv:1705.01027, and
Pasterski–Shao–Strominger, arXiv:1701.00049.

Status: all statements **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/`. The identification of this theory with any arithmetic object is a
separate statement and is not made here. No `sorry`, no axiom.
-/

open MeasureTheory Set Complex
open scoped ContDiff
open GppConformalPrimaryWavefunction GppKleinGordonPairing GppPSSRadialPairing

namespace GppPSSDilation

/-- The profile of the dilated packet: `F_λ(ω, w) = λ⁻¹ F(ω/λ, w)`. -/
noncomputable def dilProfile (l : ℝ) (F : ℝ → (Fin 1 → ℝ) → ℂ) : ℝ → (Fin 1 → ℝ) → ℂ :=
  fun om w => ((l⁻¹ : ℝ) : ℂ) * F (om / l) w

theorem mink_smul_right {d : ℕ} (X Y : Spacetime d) (l : ℝ) : mink X (l • Y) = l * mink X Y := by
  unfold mink
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Dilation covariance of packets.** `Φ_{F_λ}(X) = Φ_F(λ X)`. -/
theorem wavePacket_dilProfile {l : ℝ} (hl : 0 < l) (F : ℝ → (Fin 1 → ℝ) → ℂ) (X : Spacetime 1) :
    wavePacket (dilProfile l F) X = wavePacket F (l • X) := by
  unfold wavePacket
  set k : ℝ → ℂ := fun om => ∫ w : Fin 1 → ℝ, F om w * cexp (I * (om : ℂ) * (mink (nullVec w) (l • X) : ℝ))
    with hk
  have h1 : ∀ om : ℝ, (∫ w : Fin 1 → ℝ, dilProfile l F om w * cexp (I * (om : ℂ) * (mink (nullVec w) X : ℝ)))
      = ((l⁻¹ : ℝ) : ℂ) * k (om / l) := by
    intro om
    unfold dilProfile
    rw [hk]
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    rw [mink_smul_right]
    have hI : I * (om : ℂ) * (mink (nullVec w) X : ℝ) =
        I * ((om / l : ℝ) : ℂ) * ((l * mink (nullVec w) X : ℝ) : ℂ) := by
      have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      push_cast; field_simp
    rw [hI]; ring
  simp_rw [h1]
  have h2 : ∀ om : ℝ, ((l⁻¹ : ℝ) : ℂ) * k (om / l) = ((l⁻¹ : ℝ) : ℂ) * k (l⁻¹ * om) := by
    intro om; rw [div_eq_inv_mul]
  simp_rw [h2]
  rw [integral_const_mul, integral_comp_mul_left_Ioi k 0 (inv_pos.mpr hl)]
  simp only [mul_zero, inv_inv]
  rw [Complex.real_smul]
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp


/-- The `L²(dω dw)` pairing of profiles. -/
noncomputable def profPair (F G : ℝ → (Fin 1 → ℝ) → ℂ) : ℂ :=
  ∫ om in Ioi (0 : ℝ), ∫ w : Fin 1 → ℝ, F om w * (starRingEnd ℂ) (G om w)

/-- **Dilation scales the profile inner product by `λ⁻¹`.** -/
theorem profPair_dilProfile {l : ℝ} (hl : 0 < l) (F G : ℝ → (Fin 1 → ℝ) → ℂ) :
    profPair (dilProfile l F) (dilProfile l G) = ((l⁻¹ : ℝ) : ℂ) * profPair F G := by
  unfold profPair dilProfile
  set k : ℝ → ℂ := fun om => ∫ w : Fin 1 → ℝ, F om w * (starRingEnd ℂ) (G om w) with hk
  have h1 : ∀ om : ℝ, (∫ w : Fin 1 → ℝ, ((l⁻¹ : ℝ) : ℂ) * F (om / l) w *
      (starRingEnd ℂ) (((l⁻¹ : ℝ) : ℂ) * G (om / l) w)) = ((l⁻¹ : ℝ) : ℂ) ^ 2 * k (l⁻¹ * om) := by
    intro om
    rw [hk]; simp only
    rw [← integral_const_mul, div_eq_inv_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [map_mul, Complex.conj_ofReal]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_comp_mul_left_Ioi k 0 (inv_pos.mpr hl)]
  simp only [mul_zero, inv_inv]
  rw [Complex.real_smul]
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp


/-- **The pairing is `(2π)²` times the profile inner product** (from `pssPacketPlancherel_one`). -/
theorem kgPairing_eq_profPair {F G : ℝ → (Fin 1 → ℝ) → ℂ}
    (hsF : ContDiff ℝ ∞ (Function.uncurry F)) (hsG : ContDiff ℝ ∞ (Function.uncurry G))
    (hcF : HasCompactSupport (Function.uncurry F)) (hcG : HasCompactSupport (Function.uncurry G))
    (htF : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ)
    (htG : tsupport (Function.uncurry G) ⊆ Ioi 0 ×ˢ univ) (t : ℝ) :
    kgPairing t (wavePacket F) (wavePacket G) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * profPair F G := by
  have h := GppPSSPacket.pssPacketPlancherel_one F G hsF hsG hcF hcG htF htG t
  rw [h]
  unfold profPair
  have hpow : ∀ om : ℝ, (om : ℂ) ^ (1 - ((1 : ℕ) : ℂ)) = 1 := fun om => by simp
  simp_rw [hpow, one_mul]
  push_cast
  ring

/-- The homeomorphism `(ω, w) ↦ (ω/λ, w)`. -/
noncomputable def dilHomeo {l : ℝ} (hl : 0 < l) : (ℝ × (Fin 1 → ℝ)) ≃ₜ (ℝ × (Fin 1 → ℝ)) :=
  (Homeomorph.mulLeft₀ (l⁻¹) (inv_pos.mpr hl).ne').prodCongr (Homeomorph.refl _)

theorem uncurry_dilProfile {l : ℝ} (hl : 0 < l) (F : ℝ → (Fin 1 → ℝ) → ℂ) :
    Function.uncurry (dilProfile l F) =
      fun z => ((l⁻¹ : ℝ) : ℂ) * Function.uncurry F (dilHomeo hl z) := by
  funext z
  rcases z with ⟨a, b⟩
  simp [Function.uncurry, dilProfile, dilHomeo, div_eq_inv_mul]

theorem dil_hyps {l : ℝ} (hl : 0 < l) {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (hs : ContDiff ℝ ∞ (Function.uncurry F)) (hc : HasCompactSupport (Function.uncurry F))
    (ht : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ) :
    ContDiff ℝ ∞ (Function.uncurry (dilProfile l F)) ∧
      HasCompactSupport (Function.uncurry (dilProfile l F)) ∧
      tsupport (Function.uncurry (dilProfile l F)) ⊆ Ioi 0 ×ˢ univ := by
  rw [uncurry_dilProfile hl]
  have hE : ContDiff ℝ ∞ (dilHomeo hl) := by
    show ContDiff ℝ ∞ (fun z : ℝ × (Fin 1 → ℝ) => (l⁻¹ * z.1, z.2))
    exact (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  refine ⟨contDiff_const.mul (hs.comp hE), ?_, ?_⟩
  · exact (hc.comp_homeomorph (dilHomeo hl)).mul_left
  · intro z hz
    have hsub : dilHomeo hl '' Function.support (fun z => ((l⁻¹ : ℝ) : ℂ) * Function.uncurry F (dilHomeo hl z))
        ⊆ Function.support (Function.uncurry F) := by
      rintro _ ⟨q, hq, rfl⟩
      intro h0; apply hq; simp [h0]
    have h1 : dilHomeo hl z ∈ closure (dilHomeo hl '' Function.support
        (fun z => ((l⁻¹ : ℝ) : ℂ) * Function.uncurry F (dilHomeo hl z))) :=
      image_closure_subset_closure_image (dilHomeo hl).continuous ⟨z, hz, rfl⟩
    have h2 := ht (closure_mono hsub h1)
    have : 0 < l⁻¹ * z.1 := h2.1
    exact ⟨(mul_pos_iff_of_pos_left (inv_pos.mpr hl)).mp this, trivial⟩


/-- **The KG pairing scales by `λ⁻¹` under dilation of the packets.** -/
theorem kgPairing_dilProfile {l : ℝ} (hl : 0 < l) {F G : ℝ → (Fin 1 → ℝ) → ℂ}
    (hsF : ContDiff ℝ ∞ (Function.uncurry F)) (hsG : ContDiff ℝ ∞ (Function.uncurry G))
    (hcF : HasCompactSupport (Function.uncurry F)) (hcG : HasCompactSupport (Function.uncurry G))
    (htF : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ)
    (htG : tsupport (Function.uncurry G) ⊆ Ioi 0 ×ˢ univ) (t : ℝ) :
    kgPairing t (wavePacket (dilProfile l F)) (wavePacket (dilProfile l G)) =
      ((l⁻¹ : ℝ) : ℂ) * kgPairing t (wavePacket F) (wavePacket G) := by
  obtain ⟨hsF', hcF', htF'⟩ := dil_hyps hl hsF hcF htF
  obtain ⟨hsG', hcG', htG'⟩ := dil_hyps hl hsG hcG htG
  rw [kgPairing_eq_profPair hsF' hsG' hcF' hcG' htF' htG', profPair_dilProfile hl,
    kgPairing_eq_profPair hsF hsG hcF hcG htF htG]
  ring

/-- The unitary normalisation of the profile dilation: `U_λ F = √λ · F_λ`. -/
noncomputable def unitaryDil (l : ℝ) (F : ℝ → (Fin 1 → ℝ) → ℂ) : ℝ → (Fin 1 → ℝ) → ℂ :=
  fun om w => ((Real.sqrt l : ℝ) : ℂ) * dilProfile l F om w

/-- **`U_λ` preserves the profile inner product** (the dilation action is unitary). -/
theorem profPair_unitaryDil {l : ℝ} (hl : 0 < l) (F G : ℝ → (Fin 1 → ℝ) → ℂ) :
    profPair (unitaryDil l F) (unitaryDil l G) = profPair F G := by
  have h := profPair_dilProfile hl F G
  have hs : ((Real.sqrt l : ℝ) : ℂ) * ((Real.sqrt l : ℝ) : ℂ) = (l : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
  have e : profPair (unitaryDil l F) (unitaryDil l G) =
      ((Real.sqrt l : ℝ) : ℂ) * ((Real.sqrt l : ℝ) : ℂ) * profPair (dilProfile l F) (dilProfile l G) := by
    unfold profPair unitaryDil
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun om _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext w
    simp only [map_mul, Complex.conj_ofReal]; ring
  rw [e, h, hs]
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp

theorem dilProfile_one (F : ℝ → (Fin 1 → ℝ) → ℂ) : dilProfile 1 F = F := by
  funext om w; simp [dilProfile]

theorem dilProfile_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ → (Fin 1 → ℝ) → ℂ) :
    dilProfile a (dilProfile b F) = dilProfile (a * b) F := by
  funext om w
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [dilProfile]
  rw [div_div]
  push_cast
  field_simp

end GppPSSDilation

#print axioms GppPSSDilation.wavePacket_dilProfile
#print axioms GppPSSDilation.kgPairing_dilProfile
#print axioms GppPSSDilation.profPair_unitaryDil
#print axioms GppPSSDilation.dilProfile_mul
