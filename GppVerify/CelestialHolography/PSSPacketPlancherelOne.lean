import GppVerify.CelestialHolography.PSSRadialPairing
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The plane-wave packet Plancherel identity at `d = 1` (PSS File 3, discharged)

This module proves `GppPSSRadialPairing.PSSPacketPlancherel 1`, the named obligation of
`PSSRadialPairing.lean` at celestial dimension `d = 1` (bulk `ℝ^{1,2}`, principal series `Re Δ = 1/2`):
for smooth profiles `F, G(ω, w)` with compact support inside `{ω > 0}`, the Klein–Gordon pairing
(1705.01027 (3.6)) of the two plane-wave packets

  `Φ_F(X) = ∫_{ω>0} ∫ F(ω, w) e^{iω q(w)·X} dw dω`

on any slice `X⁰ = t` is `(2π)² ∫_{ω>0} ∫ F · conj G dw dω`. The pairing is the `L²(dω dw)` inner
product of the profiles: unitarity of the `d = 1` celestial state space, as a theorem.

The `d = 1` shadow theory (shadow `Δ ↦ 1 − Δ`, principal series `Re Δ = 1/2`) is Daniel Toupin's
(*On the Nature of Nature* and the shadow-theory axiom package); the celestial construction it
specialises is Pasterski–Shao, arXiv:1705.01027, and Pasterski–Shao–Strominger, arXiv:1701.00049.

## Proof

1. `(ω, w) ↦ k = ω(2w, 1 − w²)` is a diffeomorphism of `{ω > 0}` onto `{|k| + k₁ > 0}` with Jacobian
   `2ω(1 + w²) = 2|k|` and explicit inverse (`kinv`); `integral_kmap` is the change of variables.
2. In momentum variables the packet is `∫ P_t(k) e^{i⟨k,x⟩} dk` with the smooth compactly supported
   profile `P_t(k) = F(κ⁻¹ k) e^{−it|k|}/(2|k|)` (`wavePacket_eq_profile`).
3. `parseval_pi`: Parseval on `ℝ²` for such integrals, from Mathlib's `L²` Plancherel for the Fourier
   transform on `EuclideanSpace ℝ (Fin 2)` (with the `2π` rescaling).
4. `hasDerivAt_profile_integral`: `∂ₜ` acts as multiplication of the profile by `−i|k|`.
5. The two terms of the pairing combine to `(2π)² ∫ 2|k| P₁ conj P₂ dk`, which `integral_kmap`
   returns to `(2π)² ∫∫ F conj G`.

## Status

`pssPacketPlancherel_one` is **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/` (`scripts/check_pss_wall.py`). The identification of this theory with
any arithmetic object is a separate statement and is not made here. No `sorry`, no axiom.
-/

open MeasureTheory SchwartzMap FourierTransform Complex
open scoped Fourier RealInnerProductSpace ContDiff

namespace GppPSSFourier

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def dot2 (k x : Fin 2 → ℝ) : ℝ := k 0 * x 0 + k 1 * x 1

theorem inner_E2 (y x : E2) : ⟪y, x⟫ = dot2 (WithLp.ofLp y) (WithLp.ofLp x) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, dot2]; ring

/-- The homeomorphism `E2 ≃ₜ (Fin 2 → ℝ)`, `y ↦ 2π · y`. -/
noncomputable def scaleHomeo : E2 ≃ₜ (Fin 2 → ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
    (Homeomorph.smulOfNeZero (2 * Real.pi) (by positivity))

theorem scaleHomeo_apply (y : E2) : scaleHomeo y = (2 * Real.pi) • WithLp.ofLp y := rfl

/-- The Schwartz function `y ↦ H(2π y)` on `E2`. -/
noncomputable def toSchwartz (H : (Fin 2 → ℝ) → ℂ) (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    𝓢(E2, ℂ) :=
  (hc.comp_homeomorph scaleHomeo).toSchwartzMap (by
    have : ContDiff ℝ ∞ (scaleHomeo : E2 → (Fin 2 → ℝ)) := by
      show ContDiff ℝ ∞ (fun y : E2 => (2 * Real.pi) • WithLp.ofLp y)
      exact (PiLp.contDiff_ofLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ)).const_smul _
    exact hs.comp this)

theorem toSchwartz_apply (H : (Fin 2 → ℝ) → ℂ) (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (y : E2) :
    toSchwartz H hs hc y = H ((2 * Real.pi) • WithLp.ofLp y) := rfl


theorem integral_E2 (g : (Fin 2 → ℝ) → ℂ) : ∫ y : E2, g (WithLp.ofLp y) = ∫ z : Fin 2 → ℝ, g z :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp' (g := g)

/-- `∫ H(k) e^{i⟨k,x⟩} dk = (2π)² · 𝓕⁻(y ↦ H(2π y))(x)`. -/
theorem integral_eq_fourierInv (H : (Fin 2 → ℝ) → ℂ) (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (x : E2) :
    ∫ k : Fin 2 → ℝ, H k * cexp (I * (dot2 k (WithLp.ofLp x) : ℝ)) =
      (2 * Real.pi) ^ 2 * (𝓕⁻ (toSchwartz H hs hc)) x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp_rw [toSchwartz_apply]
  have h1 : ∫ v : E2, cexp (↑(2 * Real.pi * ⟪v, x⟫) * I) • H ((2 * Real.pi) • v.ofLp)
      = ∫ z : Fin 2 → ℝ, (fun k => H k * cexp (I * (dot2 k x.ofLp : ℝ))) ((2 * Real.pi) • z) := by
    have := integral_E2 (fun z => (fun k => H k * cexp (I * (dot2 k x.ofLp : ℝ))) ((2 * Real.pi) • z))
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [inner_E2, smul_eq_mul, dot2, Pi.smul_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  rw [h1]
  have h2 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin 2 → ℝ))
    (fun k => H k * cexp (I * (dot2 k x.ofLp : ℝ))) (2 * Real.pi)
  rw [h2]
  simp only [Module.finrank_fin_fun]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  have : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  field_simp


theorem inner_fourierInv_schwartz (a b : 𝓢(E2, ℂ)) :
    ∫ x, (starRingEnd ℂ) ((𝓕⁻ a) x) * (𝓕⁻ b) x = ∫ x, (starRingEnd ℂ) (a x) * b x := by
  have h := Lp.inner_fourier_eq (E := E2) (F := ℂ) (𝓕⁻ (a.toLp 2)) (𝓕⁻ (b.toLp 2))
  rw [FourierInvPair.fourier_fourierInv_eq, FourierInvPair.fourier_fourierInv_eq] at h
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq] at h
  rw [L2.inner_def, L2.inner_def] at h
  have hL : ∫ x, (starRingEnd ℂ) (a x) * b x
      = ∫ a_1 : E2, inner ℂ ((a.toLp 2 volume : E2 → ℂ) a_1) ((b.toLp 2 volume : E2 → ℂ) a_1) := by
    refine integral_congr_ae ?_
    filter_upwards [a.coeFn_toLp 2 volume, b.coeFn_toLp 2 volume] with x hxa hxb
    rw [hxa, hxb]; simp [RCLike.inner_apply, mul_comm]
  have hR : ∫ x, (starRingEnd ℂ) ((𝓕⁻ a) x) * (𝓕⁻ b) x
      = ∫ a_1 : E2, inner ℂ (((𝓕⁻ a).toLp 2 volume : E2 → ℂ) a_1) (((𝓕⁻ b).toLp 2 volume : E2 → ℂ) a_1) := by
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ a).coeFn_toLp 2 volume, (𝓕⁻ b).coeFn_toLp 2 volume] with x hxa hxb
    rw [hxa, hxb]; simp [RCLike.inner_apply, mul_comm]
  rw [hL, hR]; exact h.symm



theorem integral_toSchwartz_pair (H1 H2 : (Fin 2 → ℝ) → ℂ) (hs1 : ContDiff ℝ ∞ H1)
    (hc1 : HasCompactSupport H1) (hs2 : ContDiff ℝ ∞ H2) (hc2 : HasCompactSupport H2) :
    ∫ y : E2, (starRingEnd ℂ) (toSchwartz H2 hs2 hc2 y) * toSchwartz H1 hs1 hc1 y =
      ((((2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ k : Fin 2 → ℝ, H1 k * (starRingEnd ℂ) (H2 k) := by
  have h1 := integral_E2 (fun z => (fun k => (starRingEnd ℂ) (H2 k) * H1 k) ((2 * Real.pi) • z))
  have h2 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin 2 → ℝ))
    (fun k => (starRingEnd ℂ) (H2 k) * H1 k) (2 * Real.pi)
  simp only [toSchwartz_apply]
  rw [show (fun y : E2 => (starRingEnd ℂ) (H2 ((2 * Real.pi) • WithLp.ofLp y)) *
      H1 ((2 * Real.pi) • WithLp.ofLp y)) = fun y : E2 =>
      (fun z : Fin 2 → ℝ => (fun k => (starRingEnd ℂ) (H2 k) * H1 k) ((2 * Real.pi) • z))
        (WithLp.ofLp y) from rfl, h1, h2]
  simp only [Module.finrank_fin_fun]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (by positivity), Complex.real_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only; ring

theorem parseval_pi (H1 H2 : (Fin 2 → ℝ) → ℂ) (hs1 : ContDiff ℝ ∞ H1)
    (hc1 : HasCompactSupport H1) (hs2 : ContDiff ℝ ∞ H2) (hc2 : HasCompactSupport H2) :
    ∫ x : Fin 2 → ℝ, (∫ k : Fin 2 → ℝ, H1 k * cexp (I * (dot2 k x : ℝ))) *
        (starRingEnd ℂ) (∫ k : Fin 2 → ℝ, H2 k * cexp (I * (dot2 k x : ℝ))) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ k : Fin 2 → ℝ, H1 k * (starRingEnd ℂ) (H2 k) := by
  rw [← integral_E2]
  have hx : ∀ x : E2, (∫ k : Fin 2 → ℝ, H1 k * cexp (I * (dot2 k x.ofLp : ℝ))) *
        (starRingEnd ℂ) (∫ k : Fin 2 → ℝ, H2 k * cexp (I * (dot2 k x.ofLp : ℝ))) =
      ((2 * Real.pi) ^ 2) ^ 2 *
        ((starRingEnd ℂ) ((𝓕⁻ (toSchwartz H2 hs2 hc2)) x) * (𝓕⁻ (toSchwartz H1 hs1 hc1)) x) := by
    intro x
    rw [integral_eq_fourierInv H1 hs1 hc1 x, integral_eq_fourierInv H2 hs2 hc2 x]
    simp only [map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
    ring
  simp_rw [hx]
  rw [integral_const_mul, inner_fourierInv_schwartz, integral_toSchwartz_pair H1 H2 hs1 hc1 hs2 hc2]
  have hne : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (by positivity : (2 * Real.pi) ≠ 0)
  push_cast at hne ⊢
  field_simp


/-- The packet field at a fixed time, as a function of `x ∈ ℝ²`. -/
noncomputable def field (H : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∫ k : Fin 2 → ℝ, H k * cexp (I * (dot2 k x : ℝ))

theorem integrable_field_pair (H1 H2 : (Fin 2 → ℝ) → ℂ) (hs1 : ContDiff ℝ ∞ H1)
    (hc1 : HasCompactSupport H1) (hs2 : ContDiff ℝ ∞ H2) (hc2 : HasCompactSupport H2) :
    Integrable (fun x : Fin 2 → ℝ => field H1 x * (starRingEnd ℂ) (field H2 x)) := by
  have hE : ∀ (H : (Fin 2 → ℝ) → ℂ) (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (x : E2),
      field H x.ofLp = ((2 * Real.pi) ^ 2 : ℂ) * (𝓕⁻ (toSchwartz H hs hc)) x := by
    intro H hs hc x
    unfold field
    rw [integral_eq_fourierInv H hs hc x]
  have h1 : MemLp (fun x : E2 => (𝓕⁻ (toSchwartz H1 hs1 hc1)) x) 2 volume :=
    (𝓕⁻ (toSchwartz H1 hs1 hc1)).memLp 2 volume
  have h2 : MemLp (fun x : E2 => (𝓕⁻ (toSchwartz H2 hs2 hc2)) x) 2 volume :=
    (𝓕⁻ (toSchwartz H2 hs2 hc2)).memLp 2 volume
  have h3 := (h1.const_mul ((2 * Real.pi) ^ 2 : ℂ)).integrable_mul
    ((h2.const_mul ((2 * Real.pi) ^ 2 : ℂ)).star)
  have h4 : Integrable (fun x : E2 => field H1 x.ofLp * (starRingEnd ℂ) (field H2 x.ofLp)) := by
    refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.star_apply, hE H1 hs1 hc1, hE H2 hs2 hc2, star_mul', RCLike.star_def]
    rw [map_mul]
  have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integrable_comp_emb
    (g := fun x : Fin 2 → ℝ => field H1 x * (starRingEnd ℂ) (field H2 x))
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
  exact this.1 h4

end GppPSSFourier

open MeasureTheory Set
open scoped ContDiff

namespace GppPSSMomentum

noncomputable def kmap (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![2 * p 0 * p 1, p 0 * (1 - p 1 ^ 2)]

noncomputable def kjac (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * p 1, 2 * p 0; 1 - p 1 ^ 2, -(2 * p 0 * p 1)]

theorem kjac_det (p : Fin 2 → ℝ) : (kjac p).det = -(2 * p 0 * (1 + p 1 ^ 2)) := by
  simp [kjac, Matrix.det_fin_two]; ring

theorem hasFDerivAt_kmap (p : Fin 2 → ℝ) :
    HasFDerivAt kmap (Matrix.toLin' (kjac p)).toContinuousLinearMap p := by
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0) (ContinuousLinearMap.proj 0) p :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 p
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1) (ContinuousLinearMap.proj 1) p :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 p
  refine (hasFDerivAt_pi' (𝕜 := ℝ) (Φ := kmap) (x := p)
    (Φ' := (Matrix.toLin' (kjac p)).toContinuousLinearMap)).2 ?_
  intro i
  fin_cases i
  · have := ((h0.const_mul 2).mul h1)
    refine this.congr_fderiv ?_
    ext v <;> simp [kjac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] <;> ring
  · have := h0.mul ((h1.pow 2).const_sub 1)
    refine this.congr_fderiv ?_
    ext v <;> simp [kjac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] <;> ring


/-- The half-space `om > 0` (spatial parameter `w` free). -/
def halfSpace : Set (Fin 2 → ℝ) := {p | 0 < p 0}

theorem measurableSet_halfSpace : MeasurableSet halfSpace :=
  measurableSet_lt measurable_const (measurable_pi_apply 0)

theorem kmap_injOn : Set.InjOn kmap halfSpace := by
  intro p hp q hq h
  have h0 : 2 * p 0 * p 1 = 2 * q 0 * q 1 := by
    have := congrFun h 0; simpa [kmap] using this
  have h1 : p 0 * (1 - p 1 ^ 2) = q 0 * (1 - q 1 ^ 2) := by
    have := congrFun h 1; simpa [kmap] using this
  have hp0 : 0 < p 0 := hp
  have hq0 : 0 < q 0 := hq
  have hsq : (p 0 * (1 + p 1 ^ 2)) ^ 2 = (q 0 * (1 + q 1 ^ 2)) ^ 2 := by
    have e1 : (p 0 * (1 + p 1 ^ 2)) ^ 2 = (2 * p 0 * p 1) ^ 2 + (p 0 * (1 - p 1 ^ 2)) ^ 2 := by ring
    have e2 : (q 0 * (1 + q 1 ^ 2)) ^ 2 = (2 * q 0 * q 1) ^ 2 + (q 0 * (1 - q 1 ^ 2)) ^ 2 := by ring
    rw [e1, e2, h0, h1]
  have hpos1 : 0 < p 0 * (1 + p 1 ^ 2) := by positivity
  have hpos2 : 0 < q 0 * (1 + q 1 ^ 2) := by positivity
  have hE : p 0 * (1 + p 1 ^ 2) = q 0 * (1 + q 1 ^ 2) := by
    exact (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq
  have hc : p 0 = q 0 := by nlinarith
  have hd : p 1 = q 1 := by
    rw [← hc] at h0
    have : p 0 * (p 1 - q 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp0.ne'
    · linarith
  ext i; fin_cases i
  · exact hc
  · exact hd


/-- **Change of variables** `k = om (2w, 1 − w²)`: the Lebesgue integral over `k`-space of a function
supported in the image of `{om > 0}` is the `(om, w)`-integral against the Jacobian `2om(1 + w²)`. -/
theorem integral_kmap (g : (Fin 2 → ℝ) → ℂ) (hg : ∀ k, k ∉ kmap '' halfSpace → g k = 0) :
    ∫ k, g k = ∫ p in halfSpace, (2 * p 0 * (1 + p 1 ^ 2)) • g (kmap p) := by
  have h1 : ∫ k, g k = ∫ k in kmap '' halfSpace, g k :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
  rw [h1]
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin 2 → ℝ))
    measurableSet_halfSpace
    (f := kmap) (f' := fun p => (Matrix.toLin' (kjac p)).toContinuousLinearMap)
    (fun p _ => (hasFDerivAt_kmap p).hasFDerivWithinAt) kmap_injOn g
  rw [h2]
  refine setIntegral_congr_fun measurableSet_halfSpace (fun p hp => ?_)
  have hp0 : 0 < p 0 := hp
  have : |((Matrix.toLin' (kjac p)).toContinuousLinearMap).det| = 2 * p 0 * (1 + p 1 ^ 2) := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin', kjac_det,
      abs_neg, abs_of_pos (by positivity)]
  rw [this]


/-- The Euclidean norm of a point of `ℝ²`, as a smooth function away from `0`. -/
noncomputable def rad (k : Fin 2 → ℝ) : ℝ := Real.sqrt (k 0 ^ 2 + k 1 ^ 2)

/-- The image of the half-space under `kmap`: `√(k₀² + k₁²) + k₁ > 0`. -/
def kImage : Set (Fin 2 → ℝ) := {k | 0 < rad k + k 1}

theorem isOpen_kImage : IsOpen kImage := by
  unfold kImage rad
  exact isOpen_lt continuous_const (by fun_prop)

/-- The explicit inverse of `kmap`. -/
noncomputable def kinv (k : Fin 2 → ℝ) : Fin 2 → ℝ := ![(rad k + k 1) / 2, k 0 / (rad k + k 1)]

theorem rad_sq (k : Fin 2 → ℝ) : rad k ^ 2 = k 0 ^ 2 + k 1 ^ 2 := by
  unfold rad; rw [Real.sq_sqrt]; positivity

theorem rad_kmap {p : Fin 2 → ℝ} (hp : 0 < p 0) : rad (kmap p) = p 0 * (1 + p 1 ^ 2) := by
  unfold rad
  have : (kmap p) 0 ^ 2 + (kmap p) 1 ^ 2 = (p 0 * (1 + p 1 ^ 2)) ^ 2 := by simp [kmap]; ring
  rw [this, Real.sqrt_sq (by positivity)]

theorem kmap_mem_kImage {p : Fin 2 → ℝ} (hp : 0 < p 0) : kmap p ∈ kImage := by
  show 0 < rad (kmap p) + (kmap p) 1
  rw [rad_kmap hp]; simp [kmap]; nlinarith

theorem kinv_kmap {p : Fin 2 → ℝ} (hp : 0 < p 0) : kinv (kmap p) = p := by
  have hr := rad_kmap hp
  have h2 : rad (kmap p) + (kmap p) 1 = 2 * p 0 := by rw [hr]; simp [kmap]; ring
  ext i; fin_cases i
  · simp [kinv, h2]
  · simp only [kinv, h2]; simp [kmap]; field_simp

theorem kmap_kinv {k : Fin 2 → ℝ} (hk : k ∈ kImage) : kmap (kinv k) = k := by
  have hk' : 0 < rad k + k 1 := hk
  have hs := rad_sq k
  ext i; fin_cases i
  · simp [kmap, kinv]; field_simp
  · simp [kmap, kinv]; field_simp; nlinarith

theorem kinv_mem_halfSpace {k : Fin 2 → ℝ} (hk : k ∈ kImage) : kinv k ∈ halfSpace := by
  have hk' : 0 < rad k + k 1 := hk
  show 0 < (kinv k) 0
  simp [kinv]; linarith

theorem image_kmap : kmap '' halfSpace = kImage := by
  ext k; constructor
  · rintro ⟨p, hp, rfl⟩; exact kmap_mem_kImage hp
  · intro hk; exact ⟨kinv k, kinv_mem_halfSpace hk, kmap_kinv hk⟩


theorem contDiffAt_rad {k : Fin 2 → ℝ} (hk : k ∈ kImage) : ContDiffAt ℝ ∞ rad k := by
  have hk' : 0 < rad k + k 1 := hk
  have hpos : 0 < k 0 ^ 2 + k 1 ^ 2 := by
    by_contra h
    have h0 : k 0 ^ 2 + k 1 ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    have : rad k = 0 := by unfold rad; rw [h0]; simp
    have : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    linarith [this]
  unfold rad
  exact (ContDiffAt.sqrt (by fun_prop) hpos.ne')

theorem contDiffAt_kinv {k : Fin 2 → ℝ} (hk : k ∈ kImage) : ContDiffAt ℝ ∞ kinv k := by
  have hk' : 0 < rad k + k 1 := hk
  have hr := contDiffAt_rad hk
  have h1 : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ => rad q + q 1) k :=
    hr.add (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).contDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ => q 0) k := (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).contDiffAt
  refine contDiffAt_pi.2 (fun i => ?_)
  fin_cases i
  · simpa [kinv] using h1.div_const 2
  · have := h0.div h1 hk'.ne'
    simp only [kinv, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact this


/-- A function vanishing off a compact `K ⊆ kImage` and smooth on `kImage` is smooth with compact
support on all of `ℝ²`. -/
theorem contDiff_hasCompactSupport_of_extend {h : (Fin 2 → ℝ) → ℂ} {K : Set (Fin 2 → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ kImage) (hz : ∀ k, k ∉ K → h k = 0)
    (hs : ∀ k ∈ kImage, ContDiffAt ℝ ∞ h k) : ContDiff ℝ ∞ h ∧ HasCompactSupport h := by
  refine ⟨contDiff_iff_contDiffAt.2 (fun k => ?_), ?_⟩
  · by_cases hk : k ∈ kImage
    · exact hs k hk
    · have hkK : k ∉ K := fun h' => hk (hKU h')
      have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      have : h =ᶠ[nhds k] fun _ => 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hkK) (fun x hx => hz x hx)
      exact (contDiffAt_const).congr_of_eventuallyEq this
  · refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro x hx
    by_contra hxK
    exact hx (hz x hxK)


theorem rad_pos_of_mem {k : Fin 2 → ℝ} (hk : k ∈ kImage) : 0 < rad k := by
  have hk' : 0 < rad k + k 1 := hk
  have h0 : 0 ≤ rad k := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have := rad_sq k
    rw [← h] at this
    have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    rw [← h, h1] at hk'; simp at hk'

open Complex Classical in
/-- The `k`-space profile of a packet at time `t`: `φ(κ⁻¹ k) e^{−i t |k|} / (2|k|)`, extended by `0`. -/
noncomputable def profile (φ : (Fin 2 → ℝ) → ℂ) (t : ℝ) (k : Fin 2 → ℝ) : ℂ :=
  if k ∈ kImage then φ (kinv k) * cexp (-(I * (t : ℂ) * (rad k : ℂ))) * (2 * (rad k : ℂ))⁻¹ else 0

open Complex in
theorem profile_smooth (φ : (Fin 2 → ℝ) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ halfSpace) (t : ℝ) :
    ContDiff ℝ ∞ (profile φ t) ∧ HasCompactSupport (profile φ t) := by
  have hK : IsCompact (kmap '' tsupport φ) :=
    hc.isCompact.image (by unfold kmap; fun_prop)
  refine contDiff_hasCompactSupport_of_extend hK ?_ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩; exact kmap_mem_kImage (hsupp hp)
  · intro k hk
    unfold profile
    split_ifs with hki
    · have : φ (kinv k) = 0 := by
        by_contra hne
        apply hk
        refine ⟨kinv k, subset_tsupport _ hne, kmap_kinv hki⟩
      simp [this]
    · rfl
  · intro k hk
    have hkc : ContDiffAt ℝ ∞ kinv k := contDiffAt_kinv hk
    have hr : ContDiffAt ℝ ∞ (fun q => (rad q : ℂ)) k :=
      (Complex.ofRealCLM.contDiff.contDiffAt).comp k (contDiffAt_rad hk)
    have hpos : (2 * (rad k : ℂ)) ≠ 0 := by
      have := rad_pos_of_mem hk
      exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    have e1 : ContDiffAt ℝ ∞ (fun q => φ (kinv q)) k :=
      (hφ.contDiffAt).comp k hkc
    have e2 : ContDiffAt ℝ ∞ (fun q => cexp (-(I * (t : ℂ) * (rad q : ℂ)))) k :=
      (contDiff_exp.contDiffAt).comp k (ContDiffAt.neg (contDiffAt_const.mul hr))
    have e3 : ContDiffAt ℝ ∞ (fun q => φ (kinv q) * cexp (-(I * (t : ℂ) * (rad q : ℂ))) *
        (2 * (rad q : ℂ))⁻¹) k :=
      (e1.mul e2).mul ((contDiffAt_inv ℝ hpos).comp k (contDiffAt_const.mul hr))
    refine e3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_kImage.mem_nhds hk] with q hq
    simp [profile, hq]

end GppPSSMomentum

open GppConformalPrimaryWavefunction GppKleinGordonPairing GppPSSRadialPairing

namespace GppPSSPacket

theorem mink_slice (t : ℝ) (x : Fin 2 → ℝ) (w : Fin 1 → ℝ) :
    mink (nullVec w) (slicePoint t x) =
      -(1 + (w 0) ^ 2) * t + 2 * w 0 * x 0 + (1 - (w 0) ^ 2) * x 1 := by
  unfold mink nullVec slicePoint normSqW
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [GppConformalPrimaryWavefunction.eta, Fin.snoc, Fin.cons]
  ring


open MeasureTheory Set Complex

open GppPSSFourier (dot2)

/-- The phase of the packet integrand in momentum variables:
`om q(w)·X = −E t + ⟨kmap, x⟩`. -/
theorem phase_eq (om : ℝ) (t : ℝ) (x : Fin 2 → ℝ) (w : Fin 1 → ℝ) :
    om * mink (nullVec w) (slicePoint t x) =
      -(om * (1 + (w 0) ^ 2)) * t + (2 * om * w 0 * x 0 + om * (1 - (w 0) ^ 2) * x 1) := by
  rw [mink_slice]; ring


open GppPSSMomentum

/-- Reindex a packet profile `F(om, w)` (`w : Fin 1 → ℝ`) as a function on `Fin 2 → ℝ`, `p = (om, w₀)`. -/
def Fp (F : ℝ → (Fin 1 → ℝ) → ℂ) (p : Fin 2 → ℝ) : ℂ := F (p 0) (fun _ => p 1)

/-- The homeomorphism `(Fin 2 → ℝ) ≃ ℝ × (Fin 1 → ℝ)`. -/
def psi : (Fin 2 → ℝ) ≃ₜ ℝ × (Fin 1 → ℝ) where
  toFun p := (p 0, fun _ => p 1)
  invFun q := ![q.1, q.2 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by
    ext
    · simp
    · simp only [Fin.isValue]; rename_i i; fin_cases i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem Fp_eq (F : ℝ → (Fin 1 → ℝ) → ℂ) : Fp F = Function.uncurry F ∘ psi := rfl

theorem Fp_props {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (hs : ContDiff ℝ ∞ (Function.uncurry F)) (hc : HasCompactSupport (Function.uncurry F))
    (ht : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ) :
    ContDiff ℝ ∞ (Fp F) ∧ HasCompactSupport (Fp F) ∧ tsupport (Fp F) ⊆ halfSpace := by
  have hpsi : ContDiff ℝ ∞ psi := by
    show ContDiff ℝ ∞ (fun p : Fin 2 → ℝ => (p 0, fun _ : Fin 1 => p 1))
    exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk (contDiff_pi.2 fun _ => contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)
  refine ⟨hs.comp hpsi, ?_, ?_⟩
  · exact hc.comp_homeomorph psi
  · intro p hp
    have : psi p ∈ tsupport (Function.uncurry F) := by
      have hsub : psi '' Function.support (Fp F) ⊆ Function.support (Function.uncurry F) := by
        rintro _ ⟨q, hq, rfl⟩; exact hq
      have h1 : psi p ∈ closure (psi '' Function.support (Fp F)) :=
        image_closure_subset_closure_image psi.continuous ⟨p, hp, rfl⟩
      exact closure_mono hsub h1
    have h2 := ht this
    exact h2.1


/-- The energy `E = om (1 + w²)`. -/
def energy (p : Fin 2 → ℝ) : ℝ := p 0 * (1 + p 1 ^ 2)

/-- The packet integrand, in `(om, w₀)` variables, at time `t` and space point `x`. -/
noncomputable def packetIntegrand (φ : (Fin 2 → ℝ) → ℂ) (t : ℝ) (x : Fin 2 → ℝ) (p : Fin 2 → ℝ) : ℂ :=
  φ p * cexp (I * ((-(energy p) * t + dot2 (kmap p) x : ℝ) : ℂ))

theorem jacobian_profile (φ : (Fin 2 → ℝ) → ℂ) (t : ℝ) (x : Fin 2 → ℝ) {p : Fin 2 → ℝ}
    (hp : 0 < p 0) :
    (2 * p 0 * (1 + p 1 ^ 2)) • (profile φ t (kmap p) * cexp (I * (dot2 (kmap p) x : ℝ))) =
      packetIntegrand φ t x p := by
  have hr := rad_kmap hp
  have hE : 0 < energy p := by unfold energy; positivity
  have hmem := kmap_mem_kImage hp
  unfold profile packetIntegrand
  have h2 : (p 0 * (1 + p 1 ^ 2) : ℝ) = energy p := rfl
  rw [if_pos hmem, kinv_kmap hp, hr, h2]
  have hE' : (energy p : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hexp : cexp (I * ((-(energy p) * t + dot2 (kmap p) x : ℝ) : ℂ)) =
      cexp (-(I * (t : ℂ) * (energy p : ℂ))) * cexp (I * (dot2 (kmap p) x : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp, Complex.real_smul]
  have : ((2 * p 0 * (1 + p 1 ^ 2) : ℝ) : ℂ) = 2 * (energy p : ℂ) := by
    unfold energy; push_cast; ring
  rw [this]
  field_simp


theorem integrable_packetIntegrand {φ : (Fin 2 → ℝ) → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (t : ℝ) (x : Fin 2 → ℝ) : Integrable (packetIntegrand φ t x) := by
  unfold packetIntegrand
  have hcont : Continuous (fun p : Fin 2 → ℝ =>
      φ p * cexp (I * ((-(energy p) * t + dot2 (kmap p) x : ℝ) : ℂ))) := by
    refine hφ.mul ?_
    unfold energy dot2 kmap
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    fun_prop
  refine Continuous.integrable_of_hasCompactSupport hcont ?_
  exact hc.mul_right

/-- Nested iterated integral over `(om, w₀)` equals the integral over `ℝ²`. -/
theorem integral_iterated_eq {G : (Fin 2 → ℝ) → ℂ} (hG : Integrable G) :
    ∫ om : ℝ, ∫ u : ℝ, G ![om, u] = ∫ p, G p := by
  have he := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h1 : Integrable (fun q : ℝ × ℝ => G (MeasurableEquiv.finTwoArrow.symm q))
      (volume.prod volume) := by
    exact (he.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 hG
  have h2 := he.integral_comp' (g := G)
  rw [← h2, MeasureTheory.Measure.volume_eq_prod, integral_prod _ h1]
  rfl


theorem integral_fin1 (g : ℝ → ℂ) : ∫ w : Fin 1 → ℝ, g (w 0) = ∫ u : ℝ, g u :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (g := g)

theorem wavePacket_eq {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (hcont : Continuous (Function.uncurry F)) (hcs : HasCompactSupport (Function.uncurry F))
    (hz : ∀ om w, om ≤ 0 → F om w = 0) (t : ℝ) (x : Fin 2 → ℝ) :
    wavePacket F (slicePoint t x) = ∫ p, packetIntegrand (Fp F) t x p := by
  have hFp : Continuous (Fp F) := by
    have : Fp F = Function.uncurry F ∘ psi := rfl
    rw [this]; exact hcont.comp psi.continuous
  have hFpc : HasCompactSupport (Fp F) := hcs.comp_homeomorph psi
  have hint := integrable_packetIntegrand hFp hFpc t x
  rw [← integral_iterated_eq hint]
  unfold wavePacket
  have hinner : ∀ om : ℝ, (∫ w : Fin 1 → ℝ, F om w * cexp (I * (om : ℂ) * (mink (nullVec w) (slicePoint t x) : ℝ)))
      = ∫ u : ℝ, packetIntegrand (Fp F) t x ![om, u] := by
    intro om
    have : ∀ w : Fin 1 → ℝ, F om w * cexp (I * (om : ℂ) * (mink (nullVec w) (slicePoint t x) : ℝ))
        = (fun u : ℝ => packetIntegrand (Fp F) t x ![om, u]) (w 0) := by
      intro w
      have hw : w = fun _ => w 0 := by funext i; fin_cases i; rfl
      simp only [packetIntegrand, Fp, energy, dot2, kmap]
      have hph := phase_eq om t x w
      have hI : I * (om : ℂ) * (mink (nullVec w) (slicePoint t x) : ℝ)
          = I * ((om * mink (nullVec w) (slicePoint t x) : ℝ) : ℂ) := by push_cast; ring
      rw [hI, hph]
      conv_lhs => rw [hw]
      simp
    simp_rw [this]
    exact integral_fin1 (fun u => packetIntegrand (Fp F) t x ![om, u])
  simp_rw [hinner]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun om hom => ?_)
  have hom' : om ≤ 0 := not_lt.mp hom
  have : ∀ u : ℝ, packetIntegrand (Fp F) t x ![om, u] = 0 := by
    intro u; simp [packetIntegrand, Fp, hz om _ hom']
  simp [this]


theorem wavePacket_eq_profile {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (hcont : Continuous (Function.uncurry F)) (hcs : HasCompactSupport (Function.uncurry F))
    (hz : ∀ om w, om ≤ 0 → F om w = 0) (t : ℝ) (x : Fin 2 → ℝ) :
    wavePacket F (slicePoint t x) = ∫ k, profile (Fp F) t k * cexp (I * (dot2 k x : ℝ)) := by
  rw [wavePacket_eq hcont hcs hz t x]
  rw [integral_kmap (fun k => profile (Fp F) t k * cexp (I * (dot2 k x : ℝ)))]
  · have h1 : ∫ p in halfSpace, (2 * p 0 * (1 + p 1 ^ 2)) •
        (profile (Fp F) t (kmap p) * cexp (I * (dot2 (kmap p) x : ℝ)))
        = ∫ p in halfSpace, packetIntegrand (Fp F) t x p :=
      setIntegral_congr_fun measurableSet_halfSpace (fun p hp => jacobian_profile _ t x hp)
    rw [h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := packetIntegrand (Fp F) t x) (fun p hp => ?_)).symm
    have hp' : p 0 ≤ 0 := not_lt.mp (by simpa [halfSpace] using hp)
    simp [packetIntegrand, Fp, hz _ _ hp']
  · intro k hk
    rw [image_kmap] at hk
    simp [profile, hk]


open Classical in
/-- The time-independent amplitude of the profile: `profile φ t k = amp φ k · e^{−i t |k|}`. -/
noncomputable def amp (φ : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) : ℂ :=
  if k ∈ kImage then φ (kinv k) * (2 * (rad k : ℂ))⁻¹ else 0

theorem profile_eq_amp (φ : (Fin 2 → ℝ) → ℂ) (t : ℝ) (k : Fin 2 → ℝ) :
    profile φ t k = amp φ k * cexp (-(I * (t : ℂ) * (rad k : ℂ))) := by
  unfold profile amp
  split_ifs <;> simp <;> ring

theorem norm_profile_eq (φ : (Fin 2 → ℝ) → ℂ) (s t : ℝ) (k : Fin 2 → ℝ) :
    ‖profile φ s k‖ = ‖profile φ t k‖ := by
  rw [profile_eq_amp, profile_eq_amp, norm_mul, norm_mul]
  congr 1
  rw [Complex.norm_exp, Complex.norm_exp]
  simp

/-- The profile of `∂ₜ`: multiplication by `−i |k|`. -/
noncomputable def dprofile (φ : (Fin 2 → ℝ) → ℂ) (t : ℝ) (k : Fin 2 → ℝ) : ℂ :=
  -(I * (rad k : ℂ)) * profile φ t k


theorem hasDerivAt_profile_integral {φ : (Fin 2 → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ halfSpace) (t : ℝ) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ => ∫ k, profile φ s k * cexp (I * (dot2 k x : ℝ)))
      (∫ k, dprofile φ t k * cexp (I * (dot2 k x : ℝ))) t := by
  have hcont_c : Continuous (fun k : Fin 2 → ℝ => cexp (I * (dot2 k x : ℝ))) := by
    unfold dot2
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by fun_prop)))
  have hprof := profile_smooth φ hφ hc hsupp t
  have hrad : Continuous (fun k : Fin 2 → ℝ => (rad k : ℂ)) := by
    unfold rad; exact Complex.continuous_ofReal.comp (by fun_prop)
  have hdint : Integrable (fun k => dprofile φ t k * cexp (I * (dot2 k x : ℝ))) := by
    have hcd : Continuous (fun k => dprofile φ t k * cexp (I * (dot2 k x : ℝ))) := by
      unfold dprofile
      exact ((continuous_const.mul hrad).neg.mul (hprof.1.continuous)).mul hcont_c
    refine hcd.integrable_of_hasCompactSupport ?_
    unfold dprofile
    exact (hprof.2.mul_left).mul_right
  have hint : ∀ s : ℝ, Integrable (fun k => profile φ s k * cexp (I * (dot2 k x : ℝ))) := by
    intro s
    have hp := profile_smooth φ hφ hc hsupp s
    refine (hp.1.continuous.mul hcont_c).integrable_of_hasCompactSupport ?_
    exact hp.2.mul_right
  have hnorm : ∀ (s : ℝ) (k : Fin 2 → ℝ),
      ‖dprofile φ s k * cexp (I * (dot2 k x : ℝ))‖ = ‖dprofile φ t k * cexp (I * (dot2 k x : ℝ))‖ := by
    intro s k
    unfold dprofile
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_profile_eq φ s t k]
  have hdiff : ∀ k : Fin 2 → ℝ, ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ => profile φ s k * cexp (I * (dot2 k x : ℝ)))
        (dprofile φ s k * cexp (I * (dot2 k x : ℝ))) s := by
    intro k s _
    have h1 : HasDerivAt (fun u : ℝ => -(I * (u : ℂ) * (rad k : ℂ)))
        (-(I * (rad k : ℂ))) s := by
      have h := ((hasDerivAt_id s).ofReal_comp).const_mul (-(I * (rad k : ℂ)))
      have e : (fun u : ℝ => -(I * (u : ℂ) * (rad k : ℂ))) =
          fun u : ℝ => (-(I * (rad k : ℂ))) * ((id u : ℝ) : ℂ) := by
        funext u; simp only [id]; ring
      rw [e]
      simpa using h
    have h2 := (h1.cexp).const_mul (amp φ k)
    have h3 := h2.mul_const (cexp (I * (dot2 k x : ℝ)))
    have hfun : (fun s : ℝ => profile φ s k * cexp (I * (dot2 k x : ℝ))) =
        fun s : ℝ => amp φ k * cexp (-(I * (s : ℂ) * (rad k : ℂ))) * cexp (I * (dot2 k x : ℝ)) := by
      funext u; rw [profile_eq_amp]
    rw [hfun]
    refine HasDerivAt.congr_deriv h3 ?_
    unfold dprofile
    rw [profile_eq_amp]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun (s : ℝ) (k : Fin 2 → ℝ) => profile φ s k * cexp (I * (dot2 k x : ℝ)))
    (F' := fun (s : ℝ) (k : Fin 2 → ℝ) => dprofile φ s k * cexp (I * (dot2 k x : ℝ)))
    (x₀ := t) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hint s).aestronglyMeasurable)
    (hint t) hdint.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k s _ => (hnorm s k).le)
    hdint.norm
    (Filter.Eventually.of_forall hdiff)).2

end GppPSSPacket


namespace GppPSSPacket

open GppKleinGordonPairing GppPSSMomentum Complex MeasureTheory Set
open GppPSSFourier (dot2)

/-- The hypotheses of `PSSPacketPlancherel`, unpacked. -/
theorem vanish_of_tsupport {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (ht : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ) (om : ℝ) (w : Fin 1 → ℝ) (h : om ≤ 0) :
    F om w = 0 := by
  have : (om, w) ∉ tsupport (Function.uncurry F) := fun hm => by
    have := ht hm
    exact absurd (this.1) (not_lt.mpr h)
  exact (image_eq_zero_of_notMem_tsupport this : Function.uncurry F (om, w) = 0)

theorem timeDeriv_wavePacket {F : ℝ → (Fin 1 → ℝ) → ℂ}
    (hs : ContDiff ℝ ∞ (Function.uncurry F)) (hc : HasCompactSupport (Function.uncurry F))
    (ht : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ) (t : ℝ) (x : Fin 2 → ℝ) :
    timeDeriv (wavePacket F) t x = ∫ k, dprofile (Fp F) t k * cexp (I * (dot2 k x : ℝ)) := by
  obtain ⟨hφ, hφc, hφt⟩ := Fp_props hs hc ht
  have hfun : (fun s : ℝ => wavePacket F (slicePoint s x)) =
      fun s : ℝ => ∫ k, profile (Fp F) s k * cexp (I * (dot2 k x : ℝ)) := by
    funext s
    exact wavePacket_eq_profile hs.continuous hc (vanish_of_tsupport ht) s x
  unfold timeDeriv
  rw [hfun]
  exact (hasDerivAt_profile_integral hφ hφc hφt t x).deriv


theorem dprofile_smooth (φ : (Fin 2 → ℝ) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ halfSpace) (t : ℝ) :
    ContDiff ℝ ∞ (dprofile φ t) ∧ HasCompactSupport (dprofile φ t) := by
  have hK : IsCompact (kmap '' tsupport φ) :=
    hc.isCompact.image (by unfold kmap; fun_prop)
  have hp := profile_smooth φ hφ hc hsupp t
  refine contDiff_hasCompactSupport_of_extend hK ?_ ?_ ?_
  · rintro _ ⟨p, hp', rfl⟩; exact kmap_mem_kImage (hsupp hp')
  · intro k hk
    unfold dprofile
    have : profile φ t k = 0 := by
      unfold profile
      split_ifs with hki
      · have : φ (kinv k) = 0 := by
          by_contra hne
          apply hk
          exact ⟨kinv k, subset_tsupport _ hne, kmap_kinv hki⟩
        simp [this]
      · rfl
    simp [this]
  · intro k hk
    have hr : ContDiffAt ℝ ∞ (fun q => (rad q : ℂ)) k :=
      (Complex.ofRealCLM.contDiff.contDiffAt).comp k (contDiffAt_rad hk)
    unfold dprofile
    exact (contDiffAt_const.mul hr).neg.mul (hp.1.contDiffAt)


theorem integrable_mul_conj {H1 H2 : (Fin 2 → ℝ) → ℂ} (hs1 : ContDiff ℝ ∞ H1)
    (hc1 : HasCompactSupport H1) (hs2 : ContDiff ℝ ∞ H2) :
    Integrable (fun k => H1 k * (starRingEnd ℂ) (H2 k)) := by
  have hcont : Continuous (fun k => H1 k * (starRingEnd ℂ) (H2 k)) :=
    hs1.continuous.mul (Complex.continuous_conj.comp hs2.continuous)
  exact hcont.integrable_of_hasCompactSupport hc1.mul_right

theorem kgPairing_eq_k {F G : ℝ → (Fin 1 → ℝ) → ℂ}
    (hsF : ContDiff ℝ ∞ (Function.uncurry F)) (hcF : HasCompactSupport (Function.uncurry F))
    (htF : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ)
    (hsG : ContDiff ℝ ∞ (Function.uncurry G)) (hcG : HasCompactSupport (Function.uncurry G))
    (htG : tsupport (Function.uncurry G) ⊆ Ioi 0 ×ˢ univ) (t : ℝ) :
    kgPairing t (wavePacket F) (wavePacket G) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ k : Fin 2 → ℝ,
        2 * (rad k : ℂ) * (profile (Fp F) t k * (starRingEnd ℂ) (profile (Fp G) t k)) := by
  obtain ⟨hφ1, hφc1, hφt1⟩ := Fp_props hsF hcF htF
  obtain ⟨hφ2, hφc2, hφt2⟩ := Fp_props hsG hcG htG
  obtain ⟨hP1, hP1c⟩ := profile_smooth (Fp F) hφ1 hφc1 hφt1 t
  obtain ⟨hP2, hP2c⟩ := profile_smooth (Fp G) hφ2 hφc2 hφt2 t
  obtain ⟨hD1, hD1c⟩ := dprofile_smooth (Fp F) hφ1 hφc1 hφt1 t
  obtain ⟨hD2, hD2c⟩ := dprofile_smooth (Fp G) hφ2 hφc2 hφt2 t
  have hdens : ∀ x : Fin 2 → ℝ, kgDensity t (wavePacket F) (wavePacket G) x =
      GppPSSFourier.field (profile (Fp F) t) x * (starRingEnd ℂ) (GppPSSFourier.field (dprofile (Fp G) t) x)
      - GppPSSFourier.field (dprofile (Fp F) t) x * (starRingEnd ℂ) (GppPSSFourier.field (profile (Fp G) t) x) := by
    intro x
    unfold kgDensity
    rw [timeDeriv_wavePacket hsF hcF htF, timeDeriv_wavePacket hsG hcG htG,
      wavePacket_eq_profile hsF.continuous hcF (vanish_of_tsupport htF) t x,
      wavePacket_eq_profile hsG.continuous hcG (vanish_of_tsupport htG) t x]
    rfl
  unfold kgPairing
  simp_rw [hdens]
  rw [integral_sub (GppPSSFourier.integrable_field_pair _ _ hP1 hP1c hD2 hD2c)
    (GppPSSFourier.integrable_field_pair _ _ hD1 hD1c hP2 hP2c)]
  have p1 : ∫ a : Fin 2 → ℝ, GppPSSFourier.field (profile (Fp F) t) a *
        (starRingEnd ℂ) (GppPSSFourier.field (dprofile (Fp G) t) a) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ k, profile (Fp F) t k * (starRingEnd ℂ) (dprofile (Fp G) t k) :=
    GppPSSFourier.parseval_pi _ _ hP1 hP1c hD2 hD2c
  have p2 : ∫ a : Fin 2 → ℝ, GppPSSFourier.field (dprofile (Fp F) t) a *
        (starRingEnd ℂ) (GppPSSFourier.field (profile (Fp G) t) a) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ k, dprofile (Fp F) t k * (starRingEnd ℂ) (profile (Fp G) t k) :=
    GppPSSFourier.parseval_pi _ _ hD1 hD1c hP2 hP2c
  rw [p1, p2]
  have hk : ∫ k : Fin 2 → ℝ, 2 * (rad k : ℂ) * (profile (Fp F) t k * (starRingEnd ℂ) (profile (Fp G) t k))
      = -I * ((∫ k, profile (Fp F) t k * (starRingEnd ℂ) (dprofile (Fp G) t k)) -
          ∫ k, dprofile (Fp F) t k * (starRingEnd ℂ) (profile (Fp G) t k)) := by
    rw [← integral_sub (integrable_mul_conj hP1 hP1c hD2) (integrable_mul_conj hD1 hD1c hP2),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [dprofile, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
    simp [Complex.I_sq]
  rw [hk]
  ring


theorem energy_integrand (φ₁ φ₂ : (Fin 2 → ℝ) → ℂ) (t : ℝ) {p : Fin 2 → ℝ} (hp : 0 < p 0) :
    (2 * p 0 * (1 + p 1 ^ 2)) •
        (2 * (rad (kmap p) : ℂ) * (profile φ₁ t (kmap p) * (starRingEnd ℂ) (profile φ₂ t (kmap p))))
      = φ₁ p * (starRingEnd ℂ) (φ₂ p) := by
  have hE : 0 < energy p := by unfold energy; positivity
  have hr : rad (kmap p) = energy p := rad_kmap hp
  have hmem := kmap_mem_kImage hp
  have hE' : (energy p : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  simp only [profile, if_pos hmem, kinv_kmap hp, hr, Complex.real_smul]
  have h2 : ((2 * p 0 * (1 + p 1 ^ 2) : ℝ) : ℂ) = 2 * (energy p : ℂ) := by
    unfold energy; push_cast; ring
  rw [h2]
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  have hcancel : cexp (-(I * (t : ℂ) * (energy p : ℂ))) * cexp (-(-I * (t : ℂ) * (energy p : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc _ = (φ₁ p * (starRingEnd ℂ) (φ₂ p)) *
        (cexp (-(I * (t : ℂ) * (energy p : ℂ))) * cexp (-(-I * (t : ℂ) * (energy p : ℂ)))) *
        (2 * (energy p : ℂ) * 2 * (energy p : ℂ) * ((2 * (energy p : ℂ))⁻¹ * (2 * (energy p : ℂ))⁻¹)) := by
        ring
    _ = _ := by rw [hcancel]; field_simp


theorem integral_k_to_p (φ₁ φ₂ : (Fin 2 → ℝ) → ℂ) (t : ℝ)
    (hz₁ : ∀ p : Fin 2 → ℝ, p 0 ≤ 0 → φ₁ p = 0) :
    ∫ k : Fin 2 → ℝ, 2 * (rad k : ℂ) * (profile φ₁ t k * (starRingEnd ℂ) (profile φ₂ t k))
      = ∫ p : Fin 2 → ℝ, φ₁ p * (starRingEnd ℂ) (φ₂ p) := by
  rw [integral_kmap (fun k => 2 * (rad k : ℂ) * (profile φ₁ t k * (starRingEnd ℂ) (profile φ₂ t k)))]
  · have h1 : ∫ p in halfSpace, (2 * p 0 * (1 + p 1 ^ 2)) •
        (2 * (rad (kmap p) : ℂ) * (profile φ₁ t (kmap p) * (starRingEnd ℂ) (profile φ₂ t (kmap p))))
        = ∫ p in halfSpace, φ₁ p * (starRingEnd ℂ) (φ₂ p) :=
      setIntegral_congr_fun measurableSet_halfSpace (fun p hp => energy_integrand φ₁ φ₂ t hp)
    rw [h1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun p => φ₁ p * (starRingEnd ℂ) (φ₂ p))
      (fun p hp => ?_)
    have hp' : p 0 ≤ 0 := not_lt.mp (by simpa [halfSpace] using hp)
    simp [hz₁ p hp']
  · intro k hk
    rw [image_kmap] at hk
    simp [profile, hk]


theorem nested_eq {F G : ℝ → (Fin 1 → ℝ) → ℂ}
    (hsF : ContDiff ℝ ∞ (Function.uncurry F)) (hcF : HasCompactSupport (Function.uncurry F))
    (htF : tsupport (Function.uncurry F) ⊆ Ioi 0 ×ˢ univ)
    (hsG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ∫ p : Fin 2 → ℝ, Fp F p * (starRingEnd ℂ) (Fp G p) =
      ∫ om in Ioi (0 : ℝ), ∫ w : Fin 1 → ℝ, F om w * (starRingEnd ℂ) (G om w) := by
  obtain ⟨hφ1, hφc1, hφt1⟩ := Fp_props hsF hcF htF
  have hφ2 : ContDiff ℝ ∞ (Fp G) := by
    have : ContDiff ℝ ∞ psi := by
      show ContDiff ℝ ∞ (fun p : Fin 2 → ℝ => (p 0, fun _ : Fin 1 => p 1))
      exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk (contDiff_pi.2 fun _ => contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)
    exact hsG.comp this
  have hint := integrable_mul_conj hφ1 hφc1 hφ2
  rw [← integral_iterated_eq hint]
  have hin : ∀ om : ℝ, ∫ u : ℝ, Fp F ![om, u] * (starRingEnd ℂ) (Fp G ![om, u]) =
      ∫ w : Fin 1 → ℝ, F om w * (starRingEnd ℂ) (G om w) := by
    intro om
    have := integral_fin1 (fun u => F om (fun _ => u) * (starRingEnd ℂ) (G om (fun _ => u)))
    rw [show (fun u : ℝ => Fp F ![om, u] * (starRingEnd ℂ) (Fp G ![om, u])) =
      fun u : ℝ => F om (fun _ => u) * (starRingEnd ℂ) (G om (fun _ => u)) from rfl, ← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have hw : w = fun _ => w 0 := by funext i; fin_cases i; rfl
    simp only
    rw [← hw]
  simp_rw [hin]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun om hom => ?_)).symm
  have hom' : om ≤ 0 := not_lt.mp hom
  have : ∀ w : Fin 1 → ℝ, F om w * (starRingEnd ℂ) (G om w) = 0 := by
    intro w; simp [vanish_of_tsupport htF om w hom']
  simp [this]


/-- **`PSSPacketPlancherel` at `d = 1`.** For smooth packet profiles with compact support in `{ω > 0}`,
the Klein–Gordon pairing of the two plane-wave packets is `(2π)²` times the `L²(dω dw)` inner
product of the profiles. -/
theorem pssPacketPlancherel_one : PSSPacketPlancherel 1 := by
  intro F G hsF hsG hcF hcG htF htG t
  have h1 := kgPairing_eq_k hsF hcF htF hsG hcG htG t
  have hz : ∀ p : Fin 2 → ℝ, p 0 ≤ 0 → Fp F p = 0 := fun p hp => vanish_of_tsupport htF (p 0) _ hp
  have h2 := integral_k_to_p (Fp F) (Fp G) t hz
  have h3 := nested_eq hsF hcF htF hsG
  show kgPairing t (wavePacket F) (wavePacket G) = _
  rw [h1, h2, h3]
  have hpow : ∀ om : ℝ, (om : ℂ) ^ (1 - ((1 : ℕ) : ℂ)) = 1 := fun om => by simp
  simp_rw [hpow, one_mul]
  push_cast
  ring

end GppPSSPacket

namespace GppPSSPacket

/-- **The reduction (4.7) at `d = 1`, unconditional.** `kgPairing_mellinPacket` with its named
obligation `PSSPacketPlancherel 1` discharged by `pssPacketPlancherel_one`. -/
theorem kgPairing_mellinPacket_one
    {a₁ a₂ χ₁ χ₂ : ℝ → ℂ} {f₁ f₂ : (Fin 1 → ℝ) → ℂ} (c ν₁ ν₂ : ℝ)
    (hs₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun om w => a₁ om * f₁ w))
    (hs₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun om w => a₂ om * f₂ w))
    (hc₁ : HasCompactSupport (Function.uncurry fun om w => a₁ om * f₁ w))
    (hc₂ : HasCompactSupport (Function.uncurry fun om w => a₂ om * f₂ w))
    (ht₁ : tsupport (Function.uncurry fun om w => a₁ om * f₁ w) ⊆ Set.Ioi 0 ×ˢ Set.univ)
    (ht₂ : tsupport (Function.uncurry fun om w => a₂ om * f₂ w) ⊆ Set.Ioi 0 ×ˢ Set.univ)
    (ha₁ : ∀ om : ℝ, 0 < om → a₁ om = χ₁ om * (om : ℂ) ^ ((c : ℂ) + ν₁ * Complex.I - 1))
    (ha₂ : ∀ om : ℝ, 0 < om → a₂ om = χ₂ om * (om : ℂ) ^ ((c : ℂ) + ν₂ * Complex.I - 1)) (t : ℝ) :
    GppKleinGordonPairing.kgPairing t (GppPSSRadialPairing.wavePacket fun om w => a₁ om * f₁ w)
        (GppPSSRadialPairing.wavePacket fun om w => a₂ om * f₂ w) =
      (2 * Real.pi) ^ (1 + 1) * (2 / 2 ^ 1) * (∫ w, f₁ w * (starRingEnd ℂ) (f₂ w)) *
        ∫ om in Set.Ioi (0 : ℝ), χ₁ om * (starRingEnd ℂ) (χ₂ om) *
          (om : ℂ) ^ (((2 * c - 1 : ℝ) : ℂ) + (ν₁ - ν₂ : ℝ) * Complex.I - 1) := by
  have h := GppPSSRadialPairing.kgPairing_mellinPacket (d := 1) pssPacketPlancherel_one c ν₁ ν₂
    hs₁ hs₂ hc₁ hc₂ ht₁ ht₂ ha₁ ha₂ t
  simpa using h

end GppPSSPacket

#print axioms GppPSSPacket.pssPacketPlancherel_one
#print axioms GppPSSPacket.kgPairing_mellinPacket_one
