import GppVerify.CelestialHolography.PSSStateSpace
import GppVerify.CelestialHolography.PSSTimeFlip


/-!
# The Mellin transform diagonalises the dilation, and the shadow fold reflects the Mellin variable

On the radial space `L²((0, ∞), dω)` of the `d = 1` state space, the unitary dilation group `U_λ`
(`PSSStateSpace`) and the antiunitary time-sign flip `f ↦ f̄` (`PSSTimeFlip`) act on the Mellin
transform `mellinL2 = 𝓕 ∘ halfLineEquiv` (`Analysis/MellinPlancherelL2`) as follows.

* `fourier_translEquiv`: on `L²(ℝ)` the Fourier transform turns translation by `c` into multiplication
  by the phase `e^{2πicξ}` (a unitary `mulUnimod`). Proved on Schwartz functions (`fourier_translate_apply`,
  `fourier_transl_schwartz`) and extended by density.
* `mellinL2_dilL2`: **the dilation is diagonal in the Mellin variable**,
  `mellinL2 (U_λ f) = e^{2πiξ log λ} · mellinL2 f`.
* `fourier_conjLp`, `halfLineEquiv_conjL2`: the Fourier transform of a conjugate is the reflected
  conjugate, and the half-density substitution commutes with conjugation (its weight is real).
* `mellinL2_conjL2`: **the shadow fold on the Mellin side**, `mellinL2 (f̄) = conj (mellinL2 f (−·))`.
  With `Δ = ½ + iν` the reflection `ν ↦ −ν` composed with conjugation is `Δ ↦ 1 − Δ`: the time-sign flip
  is the shadow, and the principal series is its fixed locus.

The `d = 1` shadow theory is Daniel Toupin's; the celestial construction it specialises is
Pasterski–Shao, arXiv:1705.01027.

Status: all statements **proved**. No zero, no arithmetic object, no import from
`GppVerify/RiemannHypothesis/`. The identification with any arithmetic object is a separate, open
statement. No `sorry`, no axiom.
-/

open MeasureTheory Set Complex FourierTransform SchwartzMap
open scoped Fourier ENNReal
open GppMellinPlancherelL2 GppPSSStateSpace

namespace GppPSSStateSpace

theorem memLp_mulUnimod {m : ℝ → ℂ} (hm : Measurable m) (hu : ∀ x, ‖m x‖ = 1)
    (g : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun x => m x * (g : ℝ → ℂ) x) 2 volume := by
  have hmt : MemLp m ∞ volume :=
    memLp_top_of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => (hu x).le)
  exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hmt (Lp.memLp g)


/-- Multiplication by a measurable unimodular function, as a linear isometry of `L²(ℝ)`. -/
noncomputable def mulUnimod (m : ℝ → ℂ) (hm : Measurable m) (hu : ∀ x, ‖m x‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := (memLp_mulUnimod hm hu g).toLp (fun x => m x * (g : ℝ → ℂ) x)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [Pi.add_apply, hx]; ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]; ring
  norm_map' g := by
    show ‖(memLp_mulUnimod hm hu g).toLp (fun x => m x * (g : ℝ → ℂ) x)‖ = ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_mulUnimod hm hu g).aestronglyMeasurable
      (Lp.memLp g).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp [hu x]

theorem mulUnimod_ae {m : ℝ → ℂ} (hm : Measurable m) (hu : ∀ x, ‖m x‖ = 1)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (mulUnimod m hm hu g : ℝ → ℂ) =ᵐ[volume] fun x => m x * (g : ℝ → ℂ) x :=
  MemLp.coeFn_toLp (memLp_mulUnimod hm hu g)


theorem hasTemperateGrowth_add_const (c : ℝ) : Function.HasTemperateGrowth (fun x : ℝ => x + c) :=
  Function.HasTemperateGrowth.id'.add (Function.HasTemperateGrowth.const c)

/-- Translation of a Schwartz function. -/
noncomputable def schwartzTransl (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (hasTemperateGrowth_add_const c)
    ((IsometryEquiv.addRight c).isometry.antilipschitz)

theorem schwartzTransl_apply (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : schwartzTransl c ψ x = ψ (x + c) := rfl


/-- The phase `e^{2πi c ξ}` by which translation by `c` acts on the Fourier side. -/
noncomputable def phase (c : ℝ) (ξ : ℝ) : ℂ := cexp (((2 * Real.pi * (c * ξ) : ℝ) : ℂ) * I)

theorem phase_measurable (c : ℝ) : Measurable (phase c) := by
  unfold phase; fun_prop

theorem norm_phase (c ξ : ℝ) : ‖phase c ξ‖ = 1 := by
  unfold phase; rw [Complex.norm_exp_ofReal_mul_I]

/-- **Fourier transform of a translate**, pointwise: `𝓕 (f(· + c)) (ξ) = e^{2πicξ} · 𝓕 f (ξ)`. -/
theorem fourier_translate_apply (f : ℝ → ℂ) (c ξ : ℝ) :
    𝓕 (fun v => f (v + c)) ξ = phase c ξ * 𝓕 f ξ := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ (u - c) ξ : ℝ) : ℂ) * I) • f u) c
  simp only [add_sub_cancel_right] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, phase]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  push_cast
  ring


theorem translEquiv_schwartz (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    translEquiv c (ψ.toLp 2 volume) = (schwartzTransl c ψ).toLp 2 volume := by
  have h1 := translLI_ae c (ψ.toLp 2 volume)
  have h2 : (fun u => ((ψ.toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (u + c)) =ᵐ[volume]
      fun u => ψ (u + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp (ψ.coeFn_toLp 2 volume)
  refine Lp.ext (h1.trans (h2.trans ?_))
  exact ((schwartzTransl c ψ).coeFn_toLp 2 volume).symm

/-- **Fourier transform of translation, on Schwartz functions.** -/
theorem fourier_transl_schwartz (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (translEquiv c (ψ.toLp 2 volume)) =
      mulUnimod (phase c) (phase_measurable c) (norm_phase c)
        (Lp.fourierTransformₗᵢ ℝ ℂ (ψ.toLp 2 volume)) := by
  rw [translEquiv_schwartz]
  show 𝓕 ((schwartzTransl c ψ).toLp 2 volume) = mulUnimod _ _ _ (𝓕 (ψ.toLp 2 volume))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  have h1 := (𝓕 (schwartzTransl c ψ)).coeFn_toLp 2 volume
  have h2 := mulUnimod_ae (phase_measurable c) (norm_phase c) ((𝓕 ψ).toLp 2 volume)
  have h3 := (𝓕 ψ).coeFn_toLp 2 volume
  filter_upwards [h1, h2, h3] with ξ a b d
  rw [a, b, d]
  have : (schwartzTransl c ψ : ℝ → ℂ) = fun v => ψ (v + c) := rfl
  rw [SchwartzMap.fourier_coe, this, fourier_translate_apply, SchwartzMap.fourier_coe]


theorem denseRange_schwartz_toLp :
    DenseRange (fun ψ : 𝓢(ℝ, ℂ) => ψ.toLp 2 volume) := by
  have := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    ENNReal.ofNat_ne_top
  exact this

/-- **Fourier transform of translation on `L²(ℝ)`**: translation by `c` becomes multiplication by the
phase `e^{2πicξ}`. -/
theorem fourier_translEquiv (c : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (translEquiv c g) =
      mulUnimod (phase c) (phase_measurable c) (norm_phase c) (Lp.fourierTransformₗᵢ ℝ ℂ g) := by
  have hA : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) =>
      Lp.fourierTransformₗᵢ ℝ ℂ (translEquiv c g)) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (translEquiv c).continuous
  have hB : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) =>
      mulUnimod (phase c) (phase_measurable c) (norm_phase c) (Lp.fourierTransformₗᵢ ℝ ℂ g)) :=
    (mulUnimod (phase c) (phase_measurable c) (norm_phase c)).continuous.comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have := denseRange_schwartz_toLp.equalizer hA hB (funext fun ψ => fourier_transl_schwartz c ψ)
  exact congrFun this g

/-- **The Mellin transform diagonalises the dilation.** `mellinL2 (U_λ f)` is `mellinL2 f` times the
phase `e^{2πiξ log λ}`. -/
theorem mellinL2_dilL2 (l : ℝ) (f : Lp ℂ 2 μHalf) :
    mellinL2 (dilL2 l f) =
      mulUnimod (phase (Real.log l)) (phase_measurable _) (norm_phase _) (mellinL2 f) := by
  have e : halfLineEquiv (dilL2 l f) = translEquiv (Real.log l) (halfLineEquiv f) := by
    unfold dilL2
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  show Lp.fourierTransformₗᵢ ℝ ℂ (halfLineEquiv (dilL2 l f)) = _
  rw [e, fourier_translEquiv]
  rfl


theorem memLp_conj_vol (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x => (starRingEnd ℂ) ((g : ℝ → ℂ) x)) 2 volume := (Lp.memLp g).star

/-- Complex conjugation on `L²(ℝ)`, an antiunitary involution. -/
noncomputable def conjLp : Lp ℂ 2 (volume : Measure ℝ) →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := (memLp_conj_vol g).toLp _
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
    show ‖(memLp_conj_vol f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_conj_vol f).aestronglyMeasurable
      (Lp.memLp f).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp

theorem conjLp_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLp g : ℝ → ℂ) =ᵐ[volume] fun x => (starRingEnd ℂ) ((g : ℝ → ℂ) x) :=
  MemLp.coeFn_toLp (memLp_conj_vol g)

/-- Reflection `g ↦ g(−·)` on `L²(ℝ)`. -/
noncomputable def reflLI : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : ℝ => -ξ) (Measure.measurePreserving_neg volume)

theorem reflLI_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (reflLI g : ℝ → ℂ) =ᵐ[volume] fun ξ => (g : ℝ → ℂ) (-ξ) :=
  Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)


/-- Fourier transform of a conjugate, pointwise: `𝓕 (f̄) (ξ) = conj (𝓕 f (−ξ))`. -/
theorem fourier_conj_apply (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun v => (starRingEnd ℂ) (f v)) ξ = (starRingEnd ℂ) (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul]
  rw [← Complex.exp_conj]
  simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  have e : ((-2 * Real.pi * (ξ * v) : ℝ) : ℂ) * I = ((-2 * Real.pi * (-ξ * v) : ℝ) : ℂ) * -I := by
    push_cast; ring
  rw [e]

/-- The conjugate of a Schwartz function, as a Schwartz function. -/
noncomputable def schwartzConj (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ψ.postcompCLM (Complex.conjCLE.toContinuousLinearMap)

theorem schwartzConj_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : schwartzConj ψ x = (starRingEnd ℂ) (ψ x) := rfl

theorem conjLp_schwartz (ψ : 𝓢(ℝ, ℂ)) : conjLp (ψ.toLp 2 volume) = (schwartzConj ψ).toLp 2 volume := by
  refine Lp.ext ((conjLp_ae _).trans ?_)
  have h := ψ.coeFn_toLp 2 volume
  filter_upwards [h, (schwartzConj ψ).coeFn_toLp 2 volume] with x a b
  rw [a, b]; rfl

/-- **Fourier transform of conjugation, on Schwartz functions.** -/
theorem fourier_conj_schwartz (ψ : 𝓢(ℝ, ℂ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (conjLp (ψ.toLp 2 volume)) =
      conjLp (reflLI (Lp.fourierTransformₗᵢ ℝ ℂ (ψ.toLp 2 volume))) := by
  rw [conjLp_schwartz]
  show 𝓕 ((schwartzConj ψ).toLp 2 volume) = conjLp (reflLI (𝓕 (ψ.toLp 2 volume)))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  have h1 := (𝓕 (schwartzConj ψ)).coeFn_toLp 2 volume
  have h2 := conjLp_ae (reflLI ((𝓕 ψ).toLp 2 volume))
  have h3 := reflLI_ae ((𝓕 ψ).toLp 2 volume)
  have h4 := (𝓕 ψ).coeFn_toLp 2 volume
  have h3' : (fun ξ => ((reflLI ((𝓕 ψ).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) =ᵐ[volume]
      fun ξ => ((𝓕 ψ).toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) (-ξ) := h3
  have h4' : (fun ξ => ((𝓕 ψ).toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) (-ξ)) =ᵐ[volume]
      fun ξ => 𝓕 ψ (-ξ) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h4
  filter_upwards [h1, h2, h3', h4'] with ξ a b c d
  rw [a, b, c, d]
  rw [SchwartzMap.fourier_coe]
  have : (schwartzConj ψ : ℝ → ℂ) = fun v => (starRingEnd ℂ) (ψ v) := rfl
  rw [this, fourier_conj_apply, SchwartzMap.fourier_coe]


/-- **Fourier transform of conjugation on `L²(ℝ)`**: `𝓕 (ḡ) = conj (𝓕 g (−·))`. -/
theorem fourier_conjLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g) = conjLp (reflLI (Lp.fourierTransformₗᵢ ℝ ℂ g)) := by
  have hA : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) =>
      Lp.fourierTransformₗᵢ ℝ ℂ (conjLp g)) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp conjLp.continuous
  have hB : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) =>
      conjLp (reflLI (Lp.fourierTransformₗᵢ ℝ ℂ g))) :=
    conjLp.continuous.comp (reflLI.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  have := denseRange_schwartz_toLp.equalizer hA hB (funext fun ψ => fourier_conj_schwartz ψ)
  exact congrFun this g

/-- The half-density substitution commutes with conjugation (its weight `e^{-u/2}` is real). -/
theorem halfLineEquiv_conjL2 (f : Lp ℂ 2 μHalf) :
    halfLineEquiv (GppPSSTimeFlip.conjL2 f) = conjLp (halfLineEquiv f) := by
  show Tli (GppPSSTimeFlip.conjL2 f) = conjLp (Tli f)
  refine Lp.ext ?_
  have h1 : (Tli (GppPSSTimeFlip.conjL2 f) : ℝ → ℂ) =ᵐ[volume] T (GppPSSTimeFlip.conjL2 f : ℝ → ℂ) :=
    MemLp.coeFn_toLp (memLp_T _)
  have h2 := T_ae_congr (GppPSSTimeFlip.conjL2_ae f)
  have h3 := conjLp_ae (Tli f)
  have h4 : (Tli f : ℝ → ℂ) =ᵐ[volume] T (f : ℝ → ℂ) := MemLp.coeFn_toLp (memLp_T f)
  filter_upwards [h1, h2, h3, h4] with u a b c d
  rw [a, b, c, d]
  simp only [T, map_mul, Complex.conj_ofReal]

/-- **The shadow fold on the Mellin side.** The time-sign flip `f ↦ f̄` is the reflection of the Mellin
variable composed with conjugation: `mellinL2 (f̄) = conj (mellinL2 f (−·))`. On `Δ = ½ + iν` this is
`Δ ↦ 1 − Δ`. -/
theorem mellinL2_conjL2 (f : Lp ℂ 2 μHalf) :
    mellinL2 (GppPSSTimeFlip.conjL2 f) = conjLp (reflLI (mellinL2 f)) := by
  show Lp.fourierTransformₗᵢ ℝ ℂ (halfLineEquiv (GppPSSTimeFlip.conjL2 f)) = _
  rw [halfLineEquiv_conjL2, fourier_conjLp]
  rfl

end GppPSSStateSpace

#print axioms GppPSSStateSpace.fourier_translEquiv
#print axioms GppPSSStateSpace.mellinL2_dilL2
#print axioms GppPSSStateSpace.fourier_conjLp
#print axioms GppPSSStateSpace.mellinL2_conjL2
