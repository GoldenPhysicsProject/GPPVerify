import GppVerify.RiemannHypothesis.TimeBandHS
import GppVerify.RiemannHypothesis.ArchimedeanIdentification

/-!
# From real test functions to `L²(I)`: the band energy and orthonormality

`TimeBandHS` (#721) sums band energies over orthonormal families in the complex Hilbert space
`Lp ℂ 2 (volume.restrict I)`, `I = [−L/2, L/2]`; the form `BNform` lives on real test functions `g`.
This file is the bridge.

* `gLp L hg hc`: a continuous compactly supported real `g` as an element of `L²(I; ℂ)`.
* `fhat_gLp`: for `g` supported in `I`, `f̂(λ) = ∫ g(x) e^{−iλx} dx`, which is `hline g (−λ)`
  (`hline g r = ∫ g(u) e^{iru} du`).
* `bandEnergy_gLp`: `bandEnergy L R (gLp g) = (1/2π) ∫_{−R}^{R} ‖hline g r‖² dr`.
* `orthonormal_gLp`: a real-orthonormal family of such `g` is `ℂ`-orthonormal in `L²(I; ℂ)`.

No hypothesis beyond continuity, compact support in `I`; no sorry, no axiom; no zero of `ζ`.
-/

open MeasureTheory Set Complex GppTimeBand GppMeyerSpectralWeil GppArchimedeanId

noncomputable section

namespace GppBandBridge

variable {L : ℝ}

theorem memLp_real {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp (fun x : ℝ => (g x : ℂ)) 2 (volume.restrict (Iset L)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  refine MemLp.of_bound (C := C) ?_ ?_
  · exact (Complex.continuous_ofReal.comp hg).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by simpa using hC x

/-- A continuous compactly supported real function as an element of `L²(I; ℂ)`. -/
def gLp (L : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Lp ℂ 2 (volume.restrict (Iset L)) :=
  (memLp_real (L := L) hg hc).toLp _

/-- `f̂(λ) = ∫ g(x) e^{−iλx} dx` for `g` supported in `I`. -/
theorem fhat_gLp {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ∀ y : ℝ, y ∉ Iset L → g y = 0) (lam : ℝ) :
    fhat L (gLp L hg hc) lam =
      ∫ x : ℝ, Complex.exp (-(lam * x : ℝ) * Complex.I) * (g x : ℂ) := by
  unfold fhat
  have hae : (fun x : ℝ => Complex.exp (-(lam * x : ℝ) * Complex.I) * ((gLp L hg hc : Lp ℂ 2 _) x))
      =ᵐ[volume.restrict (Iset L)] fun x => Complex.exp (-(lam * x : ℝ) * Complex.I) * (g x : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_real (L := L) hg hc)] with x hx
    rw [show ((gLp L hg hc : Lp ℂ 2 _) x) = (g x : ℂ) from hx]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hs x hx]

/-- `f̂(λ) = hline g (−λ)`. -/
theorem fhat_gLp_eq_hline {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ∀ y : ℝ, y ∉ Iset L → g y = 0) (lam : ℝ) :
    fhat L (gLp L hg hc) lam = hline g (-lam) := by
  rw [fhat_gLp hg hc hs]
  unfold hline spectralTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [mul_comm]
  congr 2
  push_cast
  ring


/-- `∫_{−R}^{R} φ(−λ) dλ = ∫_{−R}^{R} φ(r) dr`. -/
theorem integral_Icc_comp_neg (R : ℝ) (φ : ℝ → ℝ) :
    ∫ lam in Icc (-R) R, φ (-lam) = ∫ r in Icc (-R) R, φ r := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Icc (-R) R = Icc (-R) R := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding φ (Icc (-R) R)
  rw [hpre] at this
  exact this

/-- **The band energy of `g` in `L²(I)` is its Fourier-side band energy:**
`bandEnergy L R g = (1/2π) ∫_{−R}^{R} ‖hline g r‖² dr`. -/
theorem bandEnergy_gLp {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ∀ y : ℝ, y ∉ Iset L → g y = 0) (R : ℝ) :
    bandEnergy L R (gLp L hg hc) =
      (1 / (2 * Real.pi)) * ∫ r in Icc (-R) R, ‖hline g r‖ ^ 2 := by
  unfold bandEnergy
  congr 1
  have h : ∀ lam : ℝ, ‖fhat L (gLp L hg hc) lam‖ ^ 2 = ‖hline g (-lam)‖ ^ 2 := fun lam => by
    rw [fhat_gLp_eq_hline hg hc hs]
  simp_rw [h]
  exact integral_Icc_comp_neg R (fun r => ‖hline g r‖ ^ 2)

/-- The `L²(I; ℂ)` inner product of two such functions is the real `L²` inner product. -/
theorem inner_gLp {g h : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hh : Continuous h) (hhc : HasCompactSupport h)
    (hsg : ∀ y : ℝ, y ∉ Iset L → g y = 0) :
    inner ℂ (gLp L hg hgc) (gLp L hh hhc) = ((∫ x : ℝ, g x * h x : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ => inner ℂ ((gLp L hg hgc : Lp ℂ 2 _) x) ((gLp L hh hhc : Lp ℂ 2 _) x))
      =ᵐ[volume.restrict (Iset L)] fun x => ((g x * h x : ℝ) : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_real (L := L) hg hgc),
      MemLp.coeFn_toLp (memLp_real (L := L) hh hhc)] with x hx1 hx2
    rw [show ((gLp L hg hgc : Lp ℂ 2 _) x) = (g x : ℂ) from hx1,
      show ((gLp L hh hhc : Lp ℂ 2 _) x) = (h x : ℂ) from hx2]
    simp [RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hsg x hx]

/-- **Orthonormality transfers.** A real-orthonormal family of continuous functions supported in `I`
is `ℂ`-orthonormal in `L²(I; ℂ)`. -/
theorem orthonormal_gLp {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ∀ y : ℝ, y ∉ Iset L → f i y = 0)
    (horth : ∀ i j, ∫ x : ℝ, f i x * f j x = if i = j then 1 else 0) :
    Orthonormal ℂ (fun i => gLp L (hf i) (hc i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_gLp (hf i) (hc i) (hf j) (hc j) (hs i), horth i j]
  split_ifs <;> simp

end GppBandBridge

#print axioms GppBandBridge.bandEnergy_gLp
#print axioms GppBandBridge.orthonormal_gLp
