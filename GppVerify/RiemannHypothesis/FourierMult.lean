/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfShift
import GppVerify.Analysis.FourierPlancherelPointwise

/-!
# Bounded multipliers on `L²(ℝ)` and the Fourier transform of translation

For a measurable `m : ℝ → ℂ` with `‖m ξ‖ ≤ C` almost everywhere, `Mult m` is the bounded operator
`f ↦ m · f` on `L²(ℝ)`. The `L²` Fourier transform `F = Lp.fourierTransformₗᵢ ℝ ℂ`
(`𝓕 f (ξ) = ∫ e^{-2πiξu} f(u) du`) turns the translation `(τ_c f)(u) = f(u + c)` into the
multiplier `e^{2πicξ}`:
`F (τ_c f) = Mult (e^{2πic·}) (F f)` (`fourier_shift`).

The proof is by density of the Schwartz class: both sides are continuous in `f`, they agree on
Schwartz functions by the pointwise translation rule, and Schwartz functions are dense in `L²`.
-/

noncomputable section

namespace GppFourierMult

open MeasureTheory FourierTransform GppAlphaHalfShift

/-- `m` is a bounded measurable multiplier. -/
structure IsMult (m : ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable m volume
  bdd : ∃ C : ℝ, ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C

theorem IsMult.mul_memLp {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) :
    MemLp (fun ξ => m ξ * (f : ℝ → ℂ) ξ) 2 volume := by
  obtain ⟨C, hC⟩ := hm.bdd
  refine MemLp.of_le_mul (Lp.memLp f) (hm.meas.mul (Lp.aestronglyMeasurable f)) (c := C) ?_
  filter_upwards [hC] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)

/-- The multiplication `f ↦ m f` as an element of `L²`. -/
def multFun {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) : L2R :=
  (hm.mul_memLp f).toLp _

theorem multFun_ae {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) :
    (multFun hm f : ℝ → ℂ) =ᵐ[volume] fun ξ => m ξ * (f : ℝ → ℂ) ξ :=
  (hm.mul_memLp f).coeFn_toLp

theorem multFun_add {m : ℝ → ℂ} (hm : IsMult m) (f g : L2R) :
    multFun hm (f + g) = multFun hm f + multFun hm g := by
  refine Lp.ext ?_
  filter_upwards [multFun_ae hm (f + g), multFun_ae hm f, multFun_ae hm g,
    Lp.coeFn_add f g, Lp.coeFn_add (multFun hm f) (multFun hm g)] with ξ h1 h2 h3 h4 h5
  rw [h1, h5, h4]
  simp only [Pi.add_apply]
  rw [h2, h3]
  ring

theorem multFun_smul {m : ℝ → ℂ} (hm : IsMult m) (c : ℂ) (f : L2R) :
    multFun hm (c • f) = c • multFun hm f := by
  refine Lp.ext ?_
  filter_upwards [multFun_ae hm (c • f), multFun_ae hm f, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (multFun hm f)] with ξ h1 h2 h3 h4
  rw [h1, h4, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h2]
  ring

/-- The multiplier operator `f ↦ m f`. -/
def Mult {m : ℝ → ℂ} (hm : IsMult m) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := multFun hm
      map_add' := multFun_add hm
      map_smul' := multFun_smul hm }
    (max (Classical.choose hm.bdd) 0) (fun f => by
      obtain hC := Classical.choose_spec hm.bdd
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [multFun_ae hm f, hC] with ξ h1 h2
      show ‖(multFun hm f : ℝ → ℂ) ξ‖ ≤ _
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (norm_nonneg _))

theorem Mult_ae {m : ℝ → ℂ} (hm : IsMult m) (f : L2R) :
    (Mult hm f : ℝ → ℂ) =ᵐ[volume] fun ξ => m ξ * (f : ℝ → ℂ) ξ :=
  multFun_ae hm f

/-! ### Phase multipliers -/

/-- The phase `ξ ↦ e^{2πicξ}`. -/
def phase (c : ℝ) (ξ : ℝ) : ℂ := Complex.exp (((2 * Real.pi * (c * ξ) : ℝ) : ℂ) * Complex.I)

theorem phase_eq_fourierChar (c ξ : ℝ) : phase c ξ = ((Real.fourierChar (c * ξ) : Circle) : ℂ) := by
  rw [Real.fourierChar_apply]
  rfl

theorem norm_phase (c ξ : ℝ) : ‖phase c ξ‖ = 1 := by
  rw [phase_eq_fourierChar]
  exact Circle.norm_coe _

theorem phase_continuous (c : ℝ) : Continuous (phase c) := by
  unfold phase
  fun_prop

theorem isMult_phase (c : ℝ) : IsMult (phase c) :=
  ⟨(phase_continuous c).aestronglyMeasurable, ⟨1, Filter.Eventually.of_forall fun ξ => by
    rw [norm_phase]⟩⟩

/-! ### Translation of Schwartz functions -/

/-- Translation `s ↦ s(· + c)` on Schwartz space. -/
def translateS (c : ℝ) : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLM ℂ (g := fun u : ℝ => u + c)
    (Function.HasTemperateGrowth.id'.add (Function.HasTemperateGrowth.const c))
    ⟨1, 1 + |c|, fun x => by
      have h1 : ‖x‖ ≤ ‖x + c‖ + |c| := by
        have := norm_sub_le (x + c) c
        rw [add_sub_cancel_right] at this
        simpa [Real.norm_eq_abs] using this
      have h2 : (0 : ℝ) ≤ ‖x + c‖ := norm_nonneg _
      have h3 : (0 : ℝ) ≤ |c| := abs_nonneg c
      calc ‖x‖ ≤ ‖x + c‖ + |c| := h1
        _ ≤ (1 + |c|) * (1 + ‖x + c‖) ^ 1 := by nlinarith⟩

theorem translateS_apply (c : ℝ) (s : SchwartzMap ℝ ℂ) (u : ℝ) :
    translateS c s u = s (u + c) := rfl

/-- Pointwise: `𝓕 (s(· + c)) (ξ) = e^{2πicξ} 𝓕 s (ξ)` for Schwartz `s`. -/
theorem fourier_translateS (c : ℝ) (s : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    ((𝓕 (translateS c s) : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ =
      phase c ξ * ((𝓕 s : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ := by
  have h := VectorFourier.fourierIntegral_comp_add_right (Real.fourierChar) volume
    (innerₗ ℝ) (⇑s) c
  have h2 : ((𝓕 (translateS c s) : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ = VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) (⇑s ∘ fun v => v + c) ξ := by
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [h2, h]
  have h3 : (innerₗ ℝ) c ξ = c * ξ := by
    simp [innerₗ_apply_apply, mul_comm]
  show 𝐞 (((innerₗ ℝ) c) ξ) • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (⇑s) ξ = _
  rw [h3, phase_eq_fourierChar, Circle.smul_def, SchwartzMap.fourier_coe]
  rfl

theorem shift_toLp (c : ℝ) (s : SchwartzMap ℝ ℂ) :
    shift c (s.toLp 2) = (translateS c s).toLp 2 := by
  refine Lp.ext ?_
  have h1 := shift_ae c (s.toLp 2)
  have h2 : ∀ᵐ u : ℝ ∂volume, ((s.toLp 2 : L2R) : ℝ → ℂ) (u + c) = s (u + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (s.coeFn_toLp 2 volume)
  filter_upwards [h1, h2, (translateS c s).coeFn_toLp 2 volume] with u e1 e2 e3
  rw [e1, e2, e3]
  rfl

theorem fourier_shift_toLp (c : ℝ) (s : SchwartzMap ℝ ℂ) :
    (𝓕 (shift c (s.toLp 2) : L2R) : L2R) = Mult (isMult_phase c) (𝓕 (s.toLp 2 : L2R) : L2R) := by
  rw [shift_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (translateS c s) : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume,
    Mult_ae (isMult_phase c) (((𝓕 s : SchwartzMap ℝ ℂ)).toLp 2),
    (𝓕 s : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume] with ξ e1 e2 e3
  rw [e1, e2, e3]
  exact fourier_translateS c s ξ

/-- **Fourier transform of translation.** `F (τ_c f) = e^{2πicξ} · F f` on `L²(ℝ)`, with
`(τ_c f)(u) = f(u + c)` and `F f(ξ) = ∫ e^{-2πiξu} f(u) du`. -/
theorem fourier_shift (c : ℝ) (f : L2R) :
    (𝓕 (shift c f : L2R) : L2R) = Mult (isMult_phase c) (𝓕 f : L2R) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hg : Continuous fun x : L2R => (𝓕 (shift c x : L2R) : L2R) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (shift c).continuous
  have hh : Continuous fun x : L2R => Mult (isMult_phase c) (𝓕 x : L2R) :=
    (Mult (isMult_phase c)).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have := hd.equalizer hg hh (funext fun s => by
    simpa using fourier_shift_toLp c s)
  exact congrFun this f

/-! ### Multiplier algebra -/

theorem IsMult.mul {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) : IsMult (fun ξ => m ξ * n ξ) := by
  refine ⟨hm.meas.mul hn.meas, ?_⟩
  obtain ⟨C, hC⟩ := hm.bdd
  obtain ⟨D, hD⟩ := hn.bdd
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with ξ h1 h2
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem IsMult.conj {m : ℝ → ℂ} (hm : IsMult m) : IsMult (fun ξ => starRingEnd ℂ (m ξ)) := by
  refine ⟨?_, ?_⟩
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hm.meas)
  · obtain ⟨C, hC⟩ := hm.bdd
    exact ⟨C, by filter_upwards [hC] with ξ h; simpa using h⟩

theorem isMult_one : IsMult (fun _ => (1 : ℂ)) :=
  ⟨aestronglyMeasurable_const, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩⟩

theorem Mult_mul {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mult hm * Mult hn = Mult (hm.mul hn) := by
  ext f : 1
  refine Lp.ext ?_
  have h1 := Mult_ae hm (Mult hn f)
  have h2 := Mult_ae hn f
  have h3 := Mult_ae (hm.mul hn) f
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  show ((Mult hm (Mult hn f) : L2R) : ℝ → ℂ) ξ = _
  rw [e1, e2, e3]
  ring

theorem Mult_one : Mult isMult_one = (1 : L2R →L[ℂ] L2R) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [Mult_ae isMult_one f] with ξ e
  rw [e]
  simp

theorem Mult_comm {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) : Mult hm * Mult hn = Mult hn * Mult hm := by
  rw [Mult_mul, Mult_mul]
  congr 1
  funext ξ
  ring

theorem Mult_congr {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) (h : ∀ ξ, m ξ = n ξ) :
    Mult hm = Mult hn := by
  have : m = n := funext h
  subst this
  rfl

/-- The adjoint of a multiplier is the multiplier by the complex conjugate. -/
theorem adjoint_Mult {m : ℝ → ℂ} (hm : IsMult m) :
    ContinuousLinearMap.adjoint (Mult hm) = Mult hm.conj := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Mult_ae hm.conj f, Mult_ae hm g] with ξ e1 e2
  rw [e1, e2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- A unimodular multiplier is unitary: `M M^* = 1`. -/
theorem Mult_mul_adjoint {m : ℝ → ℂ} (hm : IsMult m) (h1 : ∀ ξ, ‖m ξ‖ = 1) :
    Mult hm * ContinuousLinearMap.adjoint (Mult hm) = 1 := by
  rw [adjoint_Mult, Mult_mul, ← Mult_one]
  refine Mult_congr _ _ fun ξ => ?_
  show m ξ * starRingEnd ℂ (m ξ) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

theorem adjoint_Mult_mul {m : ℝ → ℂ} (hm : IsMult m) (h1 : ∀ ξ, ‖m ξ‖ = 1) :
    ContinuousLinearMap.adjoint (Mult hm) * Mult hm = 1 := by
  rw [adjoint_Mult, Mult_mul, ← Mult_one]
  refine Mult_congr _ _ fun ξ => ?_
  show starRingEnd ℂ (m ξ) * m ξ = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

theorem IsMult.sub {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) : IsMult (fun ξ => m ξ - n ξ) := by
  refine ⟨hm.meas.sub hn.meas, ?_⟩
  obtain ⟨C, hC⟩ := hm.bdd
  obtain ⟨D, hD⟩ := hn.bdd
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with ξ h1 h2
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem IsMult.add {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) : IsMult (fun ξ => m ξ + n ξ) := by
  refine ⟨hm.meas.add hn.meas, ?_⟩
  obtain ⟨C, hC⟩ := hm.bdd
  obtain ⟨D, hD⟩ := hn.bdd
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with ξ h1 h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem Mult_add {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mult (hm.add hn) = Mult hm + Mult hn := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [Mult_ae (hm.add hn) f, Mult_ae hm f, Mult_ae hn f,
    Lp.coeFn_add (Mult hm f) (Mult hn f)] with ξ e1 e2 e3 e4
  show ((Mult (hm.add hn) f : L2R) : ℝ → ℂ) ξ = ((Mult hm f + Mult hn f : L2R) : ℝ → ℂ) ξ
  rw [e1, e4]
  simp only [Pi.add_apply]
  rw [e2, e3]
  ring

theorem Mult_sub {m n : ℝ → ℂ} (hm : IsMult m) (hn : IsMult n) :
    Mult (hm.sub hn) = Mult hm - Mult hn := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [Mult_ae (hm.sub hn) f, Mult_ae hm f, Mult_ae hn f,
    Lp.coeFn_sub (Mult hm f) (Mult hn f)] with ξ e1 e2 e3 e4
  show ((Mult (hm.sub hn) f : L2R) : ℝ → ℂ) ξ = ((Mult hm f - Mult hn f : L2R) : ℝ → ℂ) ξ
  rw [e1, e4]
  simp only [Pi.sub_apply]
  rw [e2, e3]
  ring

/-! ### Reflection -/

/-- The reflection `(Θ f)(u) = f(−u)` as a linear isometry of `L²(ℝ)`. -/
def refl : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : ℝ => -u) (Measure.measurePreserving_neg volume)

theorem refl_ae (f : L2R) : (refl f : ℝ → ℂ) =ᵐ[volume] fun u => (f : ℝ → ℂ) (-u) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem refl_refl (f : L2R) : refl (refl f) = f := by
  refine Lp.ext ?_
  have h1 := refl_ae (refl f)
  have h2 : ∀ᵐ u : ℝ ∂volume, (refl f : ℝ → ℂ) (-u) = (f : ℝ → ℂ) (-(-u)) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (refl_ae f)
  filter_upwards [h1, h2] with u e1 e2
  rw [e1, e2, neg_neg]

/-- Reflection of a Schwartz function. -/
def reflS : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

theorem refl_toLp (s : SchwartzMap ℝ ℂ) : refl (s.toLp 2) = (reflS s).toLp 2 := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ u : ℝ ∂volume, ((s.toLp 2 : L2R) : ℝ → ℂ) (-u) = s (-u) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (s.coeFn_toLp 2 volume)
  filter_upwards [refl_ae (s.toLp 2), h2, (reflS s).coeFn_toLp 2 volume] with u e1 e2 e3
  rw [e1, e2, e3]
  rfl

theorem fourier_reflS (s : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    ((𝓕 (reflS s) : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ = ((𝓕 s : SchwartzMap ℝ ℂ) : ℝ → ℂ) (-ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ)) (⇑s) ξ
  have e : (⇑(reflS s) : ℝ → ℂ) = ⇑s ∘ fun x : ℝ => -x := rfl
  rw [e]
  simpa using this

/-- **Fourier transform of reflection.** `F (Θ f) = Θ (F f)`. -/
theorem fourier_refl (f : L2R) : (𝓕 (refl f : L2R) : L2R) = refl (𝓕 f : L2R) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hg : Continuous fun x : L2R => (𝓕 (refl x : L2R) : L2R) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp refl.continuous
  have hh : Continuous fun x : L2R => refl (𝓕 x : L2R) :=
    refl.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have := hd.equalizer hg hh (funext fun s => by
    show (𝓕 (refl (s.toLp 2) : L2R) : L2R) = refl (𝓕 (s.toLp 2 : L2R) : L2R)
    rw [refl_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    have h2 : ∀ᵐ u : ℝ ∂volume, (((𝓕 s : SchwartzMap ℝ ℂ).toLp 2 : L2R) : ℝ → ℂ) (-u) =
        (𝓕 s : SchwartzMap ℝ ℂ) (-u) :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        ((𝓕 s : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume)
    filter_upwards [(𝓕 (reflS s) : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume,
      refl_ae ((𝓕 s : SchwartzMap ℝ ℂ).toLp 2), h2] with u e1 e2 e3
    rw [e1, e2, e3]
    exact fourier_reflS s u)
  exact congrFun this f

end GppFourierMult
