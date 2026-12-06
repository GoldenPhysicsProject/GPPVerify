import GppVerify.RiemannHypothesis.ShadowTimeDelay
import GppVerify.RiemannHypothesis.ArithmeticEisensteinUnitarity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The lattice shadow's time delay: archimedean part plus prime part

On the celestial principal axis `Δ = 1 + iτ`, the spherical Eisenstein (cusp scattering)
coefficient of `SL₂(ℤ)\ℍ` is `φ(Δ) = Λ(2−Δ)/Λ(Δ)` (`GppEisenstein.eisensteinCoeff`), which is
unitary there (`ArithmeticEisensteinUnitarity`). This file computes its time delay and
splits it.

* `lattice_line_hasDerivAt`: `d/dτ φ(1+iτ) = −i·D(τ)·φ(1+iτ)` with
  `D(τ) = Λ'/Λ(1−iτ) + Λ'/Λ(1+iτ)`.
* `lamLog_split`: on `Re s = 1`, `s ≠ 1`: `Λ'/Λ(s) = g_∞(s) + ζ'/ζ(s)`.
* `lattice_delay_split`: `D(τ) = [g_∞(1−iτ) + g_∞(1+iτ)] + [ζ'/ζ(1−iτ) + ζ'/ζ(1+iτ)]`.
  The first bracket is the local shadow delay (the d = 2 form of
  `GppShadowTimeDelay.gInf_pair`).
* `prime_delay_abel`: the second bracket is the Abel boundary value of
  `−Σ Λ(n) (n^{−(1+σ−iτ)} + n^{−(1+σ+iτ)}) = −2 Σ Λ(n) n^{−1−σ} cos(τ log n)` as `σ → 0⁺`.

So the prime term comes out of the lattice's celestial scattering phase with no prime input
beyond the lattice `SL₂(ℤ)` itself. This is the decomposition, not e_corr on the window class:
the lattice is where `ℤ` enters. Source: Heart (D5), Dec 6 2026.
-/

open Complex Filter Topology

namespace GppLatticeShadow

open GppEisenstein

/-- `Λ'/Λ`, `Λ` Mathlib's completed zeta. -/
noncomputable def lamLog (s : ℂ) : ℂ := deriv completedRiemannZeta s / completedRiemannZeta s

lemma completed_ne_zero_of_re_one {s : ℂ} (h : s.re = 1) : completedRiemannZeta s ≠ 0 := by
  have hpos : 0 < s.re := by rw [h]; norm_num
  rw [GppCompletedZetaReality.completedZeta_eq_GammaR_mul_zeta hpos]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hpos) (riemannZeta_ne_zero_of_one_le_re h.ge)

/-- **The lattice shadow's time delay.** -/
theorem lattice_line_hasDerivAt (τ : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun u : ℝ => eisensteinCoeff (1 + u * I))
      (-(I * (lamLog (1 - τ * I) + lamLog (1 + τ * I))) * eisensteinCoeff (1 + τ * I)) τ := by
  have hfun : (fun u : ℝ => eisensteinCoeff (1 + u * I)) =
      fun u : ℝ => completedRiemannZeta (1 - u * I) / completedRiemannZeta (1 + u * I) := by
    funext u
    rw [eisensteinCoeff_eq_shadow_ratio, show (2 : ℂ) - (1 + u * I) = 1 - u * I by ring]
  have rep : (1 + (τ : ℂ) * I).re = 1 := by simp
  have rem : (1 - (τ : ℂ) * I).re = 1 := by simp
  have h0p : (1 : ℂ) + τ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h0m : (1 : ℂ) - τ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1p : (1 : ℂ) + τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  have h1m : (1 : ℂ) - τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  have hb0 := completed_ne_zero_of_re_one rep
  have ha0 := completed_ne_zero_of_re_one rem
  have dB : HasDerivAt completedRiemannZeta (deriv completedRiemannZeta (1 + τ * I)) (1 + τ * I) :=
    (differentiableAt_completedZeta h0p h1p).hasDerivAt
  have dA : HasDerivAt completedRiemannZeta (deriv completedRiemannZeta (1 - τ * I)) (1 - τ * I) :=
    (differentiableAt_completedZeta h0m h1m).hasDerivAt
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
  have hlp : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) I τ := by
    simpa using (h1.mul_const I).const_add (1 : ℂ)
  have hlm : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * I) (-I) τ := by
    simpa using (h1.mul_const I).const_sub (1 : ℂ)
  have hb := dB.comp τ hlp
  have ha := dA.comp τ hlm
  have hq := ha.div hb hb0
  rw [hfun, eisensteinCoeff_eq_shadow_ratio, show (2 : ℂ) - (1 + τ * I) = 1 - τ * I by ring]
  refine hq.congr_deriv ?_
  simp only [Function.comp, lamLog]
  field_simp
  ring

/-- **Archimedean plus prime.** On `Re s = 1`, `s ≠ 1`: `Λ'/Λ = g_∞ + ζ'/ζ`. -/
theorem lamLog_split {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) :
    lamLog s = GppArchimedeanScattering.gInf s + deriv riemannZeta s / riemannZeta s := by
  have hpos : 0 < s.re := by rw [hs]; norm_num
  have hev : completedRiemannZeta =ᶠ[𝓝 s] fun z => Gammaℝ z * riemannZeta z := by
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
      (show s ∈ Complex.re ⁻¹' Set.Ioi 0 from hpos)] with z hz
    exact GppCompletedZetaReality.completedZeta_eq_GammaR_mul_zeta hz
  have hp := GppShadowTimeDelay.half_ne_neg_nat hpos
  have hG := GppShadowTimeDelay.differentiableAt_gammaR hp
  have hZ := differentiableAt_riemannZeta hs1
  have hG0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have hZ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.ge
  have hm : HasDerivAt (fun z => Gammaℝ z * riemannZeta z)
      (deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s) s :=
    hG.hasDerivAt.mul hZ.hasDerivAt
  unfold lamLog
  rw [hev.deriv_eq, hm.deriv,
    GppCompletedZetaReality.completedZeta_eq_GammaR_mul_zeta hpos,
    GppShadowTimeDelay.deriv_gammaR_eq hp hG0]
  field_simp
  ring

/-- **The delay splits** into the local shadow delay and the prime delay. -/
theorem lattice_delay_split (τ : ℝ) (hτ : τ ≠ 0) :
    lamLog (1 - τ * I) + lamLog (1 + τ * I) =
      (GppArchimedeanScattering.gInf (1 - τ * I) + GppArchimedeanScattering.gInf (1 + τ * I)) +
      (deriv riemannZeta (1 - τ * I) / riemannZeta (1 - τ * I) +
        deriv riemannZeta (1 + τ * I) / riemannZeta (1 + τ * I)) := by
  have rep : (1 + (τ : ℂ) * I).re = 1 := by simp
  have rem : (1 - (τ : ℂ) * I).re = 1 := by simp
  have h1p : (1 : ℂ) + τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  have h1m : (1 : ℂ) - τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  rw [lamLog_split rem h1m, lamLog_split rep h1p]
  ring

/-- `ζ'/ζ` on `Re s = 1` is the Abel boundary value of `−Σ Λ(n) n^{−s−σ}`. -/
theorem zeta_logDeriv_abel {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) :
    Tendsto (fun σ : ℝ => -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + σ))
      (𝓝[>] 0) (𝓝 (deriv riemannZeta s / riemannZeta s)) := by
  have han : AnalyticAt ℂ riemannZeta s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ)
    · intro z hz
      exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hs1
  have hcont : ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
    han.deriv.continuousAt.div han.continuousAt (riemannZeta_ne_zero_of_one_le_re hs.ge)
  have hpath : Tendsto (fun σ : ℝ => s + (σ : ℂ)) (𝓝[>] 0) (𝓝 s) := by
    have : Tendsto (fun σ : ℝ => s + (σ : ℂ)) (𝓝 0) (𝓝 (s + ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ (hcont.tendsto.comp hpath)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hre : 1 < (s + (σ : ℂ)).re := by simpa [hs] using hσ
  show deriv riemannZeta (s + σ) / riemannZeta (s + σ) = _
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  ring

/-- **The prime delay as a boundary value.** -/
theorem prime_delay_abel (τ : ℝ) (hτ : τ ≠ 0) :
    Tendsto (fun σ : ℝ =>
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 - τ * I + σ) +
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + τ * I + σ))
      (𝓝[>] 0)
      (𝓝 (deriv riemannZeta (1 - τ * I) / riemannZeta (1 - τ * I) +
        deriv riemannZeta (1 + τ * I) / riemannZeta (1 + τ * I))) := by
  have rep : (1 + (τ : ℂ) * I).re = 1 := by simp
  have rem : (1 - (τ : ℂ) * I).re = 1 := by simp
  have h1p : (1 : ℂ) + τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  have h1m : (1 : ℂ) - τ * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hτ this
  exact (zeta_logDeriv_abel rem h1m).add (zeta_logDeriv_abel rep h1p)

end GppLatticeShadow

#print axioms GppLatticeShadow.lattice_line_hasDerivAt
#print axioms GppLatticeShadow.lamLog_split
#print axioms GppLatticeShadow.lattice_delay_split
#print axioms GppLatticeShadow.zeta_logDeriv_abel
#print axioms GppLatticeShadow.prime_delay_abel
