import GppVerify.Analysis.MellinPlancherelL2
import GppVerify.CelestialHolography.PSSDilation


/-!
# The unitary dilation group on the `d = 1` state space

The radial (`ω`) factor of the `d = 1` celestial state space is `L²((0, ∞), dω)`
(`PSSPacketPlancherelOne`: the Klein–Gordon pairing of packets is `(2π)²` times the profile inner
product). This module builds the dilation action on it as a group of **unitaries** and ties it to
the profile dilation of `PSSDilation`.

* `translEquiv c`: translation `g ↦ g(· + c)` as a unitary of `L²(ℝ)`.
* `dilL2 λ`: the unitary of `L²((0, ∞), dω)` obtained by transporting translation by `log λ` through
  the half-density substitution `halfLineEquiv` (`MellinPlancherelL2`), so that the Mellin
  transform `mellinL2 = 𝓕 ∘ halfLineEquiv` diagonalises it.
* `dilL2_ae`: `(U_λ f)(ω) = λ^{-1/2} f(ω/λ)` almost everywhere.
* `dilL2_mul`, `dilL2_one`: `U_a U_b = U_{ab}`, `U_1 = id` — a unitary group.
* `unitaryDil_apply`, `dilL2_eq_unitaryDil`: `U_λ` extends, fibrewise in `w`, the profile dilation
  `PSSDilation.unitaryDil`.

The `d = 1` shadow theory (shadow `Δ ↦ 1 − Δ`, principal series `Re Δ = 1/2`) is Daniel Toupin's; the
celestial construction it specialises is Pasterski–Shao, arXiv:1705.01027.

Status: all statements **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/`. The identification of this theory with any arithmetic object is a
separate, open statement. No `sorry`, no axiom.
-/

open MeasureTheory Set Complex
open GppMellinPlancherelL2

namespace GppPSSStateSpace

/-- Translation `g ↦ g(· + c)` on `L²(ℝ)`, as a linear isometry. -/
noncomputable def translLI (c : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : ℝ => u + c) (measurePreserving_add_right volume c)

theorem translLI_ae (c : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (translLI c g : ℝ → ℂ) =ᵐ[volume] fun u => (g : ℝ → ℂ) (u + c) := by
  have := Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume c)
  exact this


theorem translLI_trans_neg (c : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    translLI c (translLI (-c) g) = g := by
  have h1 := translLI_ae c (translLI (-c) g)
  have h2 := translLI_ae (-c) g
  have h3 : (fun u => ((translLI (-c) g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (u + c)) =ᵐ[volume]
      fun u => (g : ℝ → ℂ) (u + c + -c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp h2
  refine Lp.ext (h1.trans (h3.trans (Filter.Eventually.of_forall fun u => ?_)))
  simp

/-- Translation as a unitary of `L²(ℝ)`. -/
noncomputable def translEquiv (c : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (translLI c) fun g => ⟨translLI (-c) g, translLI_trans_neg c g⟩

/-- **The dilation on `L²((0,∞), dx)`**, transported from translation by `log λ` on `L²(ℝ)` through
the half-density substitution: `(U_λ f)(x) = λ^{-1/2} f(x/λ)`. -/
noncomputable def dilL2 (l : ℝ) : Lp ℂ 2 μHalf ≃ₗᵢ[ℂ] Lp ℂ 2 μHalf :=
  halfLineEquiv.trans ((translEquiv (Real.log l)).trans halfLineEquiv.symm)


theorem halfLineEquiv_symm_eq (g : Lp ℂ 2 (volume : Measure ℝ)) : halfLineEquiv.symm g = Sli g := by
  apply halfLineEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Tli_Sli g).symm

/-- **The dilation acts as `(U_λ f)(x) = λ^{-1/2} f(x/λ)`.** -/
theorem dilL2_ae {l : ℝ} (hl : 0 < l) (f : Lp ℂ 2 μHalf) :
    (dilL2 l f : ℝ → ℂ) =ᵐ[μHalf] fun x => ((l ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (f : ℝ → ℂ) (x / l) := by
  have e1 : dilL2 l f = Sli (translLI (Real.log l) (Tli f)) := by
    show halfLineEquiv.symm (translEquiv (Real.log l) (halfLineEquiv f)) = _
    rw [halfLineEquiv_symm_eq]; rfl
  rw [e1]
  have h1 : (Sli (translLI (Real.log l) (Tli f)) : ℝ → ℂ) =ᵐ[μHalf]
      S (translLI (Real.log l) (Tli f) : ℝ → ℂ) := MemLp.coeFn_toLp (memLp_S _)
  have h2 : (translLI (Real.log l) (Tli f) : ℝ → ℂ) =ᵐ[volume]
      fun u => (Tli f : ℝ → ℂ) (u + Real.log l) := translLI_ae _ _
  have h3 : (fun u => (Tli f : ℝ → ℂ) (u + Real.log l)) =ᵐ[volume]
      fun u => T (f : ℝ → ℂ) (u + Real.log l) := by
    have : (Tli f : ℝ → ℂ) =ᵐ[volume] T (f : ℝ → ℂ) := MemLp.coeFn_toLp (memLp_T f)
    exact (measurePreserving_add_right volume (Real.log l)).quasiMeasurePreserving.ae_eq_comp this
  have h4 := S_ae_congr (h2.trans h3)
  refine h1.trans (h4.trans ?_)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [S, T]
  have hlog : Real.exp (-(-Real.log x + Real.log l)) = x / l := by
    rw [neg_add, neg_neg, Real.exp_add, Real.exp_neg, Real.exp_log hx', Real.exp_log hl]
    field_simp
  rw [hlog]
  have hs : (Real.exp (-(-Real.log x + Real.log l) / 2) : ℝ) = (x ^ (1/2 : ℝ)) * (l ^ (-(1/2 : ℝ))) := by
    rw [Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hl, ← Real.exp_add]
    congr 1; ring
  have hx2 : x ^ (-(1/2 : ℝ)) * x ^ (1/2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx']; norm_num
  have hreal : x ^ (-(1/2 : ℝ)) * ((x ^ (1/2 : ℝ)) * (l ^ (-(1/2 : ℝ)))) = l ^ (-(1/2 : ℝ)) := by
    rw [← mul_assoc, hx2, one_mul]
  rw [hs, ← mul_assoc]
  have hc : ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ) * (((x ^ (1/2 : ℝ)) * (l ^ (-(1/2 : ℝ))) : ℝ) : ℂ) =
      ((l ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by exact_mod_cast hreal
  rw [hc]


theorem translEquiv_add (c d : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    translEquiv c (translEquiv d g) = translEquiv (c + d) g := by
  have h1 := translLI_ae c (translLI d g)
  have h2 := translLI_ae d g
  have h3 : (fun u => ((translLI d g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (u + c)) =ᵐ[volume]
      fun u => (g : ℝ → ℂ) (u + c + d) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp h2
  have h4 := translLI_ae (c + d) g
  refine Lp.ext (h1.trans (h3.trans ?_))
  have h5 : (fun u => (g : ℝ → ℂ) (u + c + d)) =ᵐ[volume] fun u => (g : ℝ → ℂ) (u + (c + d)) :=
    Filter.Eventually.of_forall fun u => by simp only [add_assoc]
  exact h5.trans h4.symm

theorem translEquiv_zero (g : Lp ℂ 2 (volume : Measure ℝ)) : translEquiv 0 g = g := by
  refine Lp.ext ((translLI_ae 0 g).trans (Filter.Eventually.of_forall fun u => ?_))
  simp

/-- **The dilations form a group of unitaries**: `U_a U_b = U_{ab}`. -/
theorem dilL2_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : Lp ℂ 2 μHalf) :
    dilL2 a (dilL2 b f) = dilL2 (a * b) f := by
  unfold dilL2
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [translEquiv_add, Real.log_mul ha.ne' hb.ne']

theorem dilL2_one (f : Lp ℂ 2 μHalf) : dilL2 1 f = f := by
  unfold dilL2
  simp [translEquiv_zero]


theorem unitaryDil_apply {l : ℝ} (hl : 0 < l) (F : ℝ → (Fin 1 → ℝ) → ℂ) (om : ℝ) (w : Fin 1 → ℝ) :
    GppPSSDilation.unitaryDil l F om w = ((l ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F (om / l) w := by
  unfold GppPSSDilation.unitaryDil GppPSSDilation.dilProfile
  have h : Real.sqrt l * l⁻¹ = l ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one l, ← Real.rpow_add hl]
    norm_num
  rw [← mul_assoc]
  congr 1
  rw [← h]; push_cast; ring

/-- **The `L²` dilation extends the profile dilation, fibrewise in `w`**: if `f` represents
`ω ↦ F(ω, w)` then `U_λ f` represents `ω ↦ (U_λ F)(ω, w)`. -/
theorem dilL2_eq_unitaryDil {l : ℝ} (hl : 0 < l) (F : ℝ → (Fin 1 → ℝ) → ℂ) (w : Fin 1 → ℝ)
    (f : Lp ℂ 2 μHalf) (hf : (f : ℝ → ℂ) =ᵐ[μHalf] fun om => F om w) :
    (dilL2 l f : ℝ → ℂ) =ᵐ[μHalf] fun om => GppPSSDilation.unitaryDil l F om w := by
  refine (dilL2_ae hl f).trans ?_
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
  have h2 : (fun x => (f : ℝ → ℂ) (x / l)) =ᵐ[μHalf] fun x => F (x / l) w := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp hq hf
  filter_upwards [h2] with x hx
  rw [unitaryDil_apply hl, hx]

end GppPSSStateSpace

#print axioms GppPSSStateSpace.dilL2_ae
#print axioms GppPSSStateSpace.dilL2_mul
#print axioms GppPSSStateSpace.dilL2_one
#print axioms GppPSSStateSpace.dilL2_eq_unitaryDil
