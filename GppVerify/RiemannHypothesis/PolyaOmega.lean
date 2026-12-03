import GppVerify.RiemannHypothesis.PolyaPhiXi
import GppVerify.Analysis.FourierPlancherelPointwise
import GppVerify.CelestialHolography.PSSMixing

/-!
# The state Ω: Pólya's `Φ` as a radial state of the celestial space

`Ω ∈ L²((0,∞), dω)` is the radial state whose half-density profile (`halfLineEquiv`, `ω = e^{-u}`) is
Pólya's `Φ`. Since `Φ` is real, even and decays like `exp(−e^{2|u|})` (`PolyaPhi`), and its Fourier
transform is `ξ(½ + it)` (`PolyaPhiXi`):

* `memLp_Phi`, `integrable_Phi`: `Φ ∈ L¹ ∩ L²(ℝ)`.
* `Omega`: the state; `mellinL2_Omega`: `mellinL2 Ω = 𝓕 Φ`.
* `mellinL2_Omega_ae`: **the Mellin transform of Ω on the principal series is `ξ(½ + 2πiξ)`**
  (a.e.), via the pointwise Plancherel theorem (`GppPlancherelPointwise`).
* `Omega_correlation`: the dilation correlation `⟨Ω, U_λ Ω⟩` is the Fourier transform of the density
  `|ξ(½ + 2πiξ)|²` (`mellinL2_dilL2` of the celestial diagonalisation, `PSSMixing`).
* `xi_half_line_eq_zero_iff`: on the critical line `ξ` vanishes exactly where `ζ` does.
* `Omega_density_zero_iff`: **the zeros are the holes of Ω's dilation spectral density**: for real
  `ξ`, `|ξ(½ + 2πiξ)|² = 0` iff `ζ(½ + 2πiξ) = 0`.
* `Omega_flip`: **Ω is fixed by the shadow fold** (`conjL2 Ω = Ω`, `Φ` being real).

This module joins the celestial radial space to the arithmetic function `ξ`; the celestial theory
itself (`CelestialHolography/PSS*`) is arithmetic-free and unchanged. The correlation of Ω has a
Lebesgue-continuous spectrum (`dilL2_mixing`), so the zeros enter as zeros of a smooth density, not as
atoms; the identification `ShadowIso shadowZeta C` is a separate statement.

Status: all statements **proved**. No `sorry`, no axiom.
-/

open Complex Filter Topology MeasureTheory Set GppMellinPlancherelL2 GppPSSStateSpace HurwitzZeta
open scoped Real FourierTransform

namespace GppPolyaPhi

theorem integrable_exp_neg_two_abs : Integrable (fun u : ℝ => Real.exp (-(2 : ℝ) * |u|)) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(2 : ℝ) * |u|)) (Iic 0) volume := by
    have := integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0
    refine this.congr_fun (fun u hu => ?_) measurableSet_Iic
    simp only [mem_Iic] at hu
    rw [abs_of_nonpos hu]; ring_nf
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-(2 : ℝ) * |u|)) (Ioi 0) volume := by
    have := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
    refine this.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hu
    rw [abs_of_pos hu]
  have h3 : IntegrableOn (fun u : ℝ => Real.exp (-(2 : ℝ) * |u|)) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr h2
  have := h1.union h3
  rwa [Iic_union_Ici, integrableOn_univ] at this

theorem abs_Phi_le_exp : ∃ C : ℝ, ∀ u : ℝ, |Phi u| ≤ C * Real.exp (-(2 : ℝ) * |u|) := by
  obtain ⟨C, hC⟩ := Phi_decay
  refine ⟨|C|, fun u => ?_⟩
  have h1 : 2 * |u| + 1 ≤ Real.exp (2 * |u|) := by linarith [Real.add_one_le_exp (2 * |u|)]
  have h2 : Real.exp (-Real.exp (2 * |u|)) ≤ Real.exp (-(2 : ℝ) * |u|) :=
    Real.exp_le_exp.mpr (by linarith)
  calc |Phi u| ≤ C * Real.exp (-Real.exp (2 * |u|)) := hC u
    _ ≤ |C| * Real.exp (-Real.exp (2 * |u|)) := by gcongr; exact le_abs_self C
    _ ≤ |C| * Real.exp (-(2 : ℝ) * |u|) := by gcongr

theorem integrable_Phi : Integrable (fun u : ℝ => ((Phi u : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := abs_Phi_le_exp
  refine (integrable_exp_neg_two_abs.const_mul C).mono'
    (Complex.continuous_ofReal.comp continuous_Phi).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hC u

theorem memLp_Phi : MemLp (fun u : ℝ => ((Phi u : ℝ) : ℂ)) 2 := by
  obtain ⟨C, hC⟩ := abs_Phi_le_exp
  have hmeas : AEStronglyMeasurable (fun u : ℝ => ((Phi u : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp continuous_Phi).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hb : ∀ u : ℝ, |Phi u| ≤ |C| := fun u => by
    have h1 := hC u
    have h2 : Real.exp (-(2 : ℝ) * |u|) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg u])
    calc |Phi u| ≤ C * Real.exp (-(2 : ℝ) * |u|) := h1
      _ ≤ |C| * Real.exp (-(2 : ℝ) * |u|) := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have hint : Integrable (fun u : ℝ => |C| * ‖((Phi u : ℝ) : ℂ)‖) := integrable_Phi.norm.const_mul _
  refine hint.mono' ((hmeas.norm.pow 2) ) (Eventually.of_forall fun u => ?_)
  have e : ‖‖((Phi u : ℝ) : ℂ)‖ ^ 2‖ = |Phi u| ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e2 : ‖((Phi u : ℝ) : ℂ)‖ = |Phi u| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [e, e2]
  have := hb u
  nlinarith [abs_nonneg (Phi u)]


/-- Pólya's `Φ` as a class in `L²(ℝ)`. -/
noncomputable def PhiL2 : Lp ℂ 2 (volume : Measure ℝ) := memLp_Phi.toLp _

/-- **The state Ω**: the radial state `Ω ∈ L²((0,∞), dω)` whose half-density profile is `Φ`. -/
noncomputable def Omega : Lp ℂ 2 μHalf := halfLineEquiv.symm PhiL2

theorem mellinL2_Omega : mellinL2 Omega = 𝓕 PhiL2 := by
  unfold Omega mellinL2
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **The Mellin transform of Ω on the principal series is `ξ(½ + 2πiξ)`.** -/
theorem mellinL2_Omega_ae :
    (mellinL2 Omega : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ => GppLogDerivZeroFree.xi (1 / 2 + 2 * π * I * ξ) := by
  rw [mellinL2_Omega]
  have h := GppPlancherelPointwise.lpFourier_eq_fourierIntegral integrable_Phi memLp_Phi
  refine h.trans (Eventually.of_forall fun ξ => ?_)
  show 𝓕 (fun u : ℝ => ((Phi u : ℝ) : ℂ)) ξ = _
  rw [Real.fourier_eq]
  have h2 := fourier_Phi_eq_xi (-(2 * π * ξ))
  have h3 : ∀ u : ℝ, 𝐞 (-inner ℝ u ξ) • ((Phi u : ℝ) : ℂ) =
      ((Phi u : ℝ) : ℂ) * cexp (I * ((-(2 * π * ξ) : ℝ) : ℂ) * u) := by
    intro u
    have hin : inner ℝ u ξ = u * ξ := by simp [mul_comm]
    rw [hin, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
    congr 2
    push_cast; ring
  have h4 : (fun u : ℝ => 𝐞 (-inner ℝ u ξ) • ((Phi u : ℝ) : ℂ)) =
      fun u : ℝ => ((Phi u : ℝ) : ℂ) * cexp (I * ((-(2 * π * ξ) : ℝ) : ℂ) * u) := funext h3
  rw [h4, h2]
  have h5 : (1 / 2 : ℂ) + I * ((-(2 * π * ξ) : ℝ) : ℂ) = 1 - (1 / 2 + 2 * π * I * ξ) := by
    push_cast; ring
  rw [h5, GppLogDerivZeroFree.xi_one_sub]


/-- **The dilation correlation of Ω** is the Fourier transform of the density `|ξ(½ + 2πiξ)|²`. -/
theorem Omega_correlation (l : ℝ) :
    inner ℂ Omega (dilL2 l Omega) =
      ∫ ξ : ℝ, phase (Real.log l) ξ *
        ((‖GppLogDerivZeroFree.xi (1 / 2 + 2 * π * I * ξ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mellinL2.inner_map_map Omega (dilL2 l Omega), mellinL2_dilL2, inner_mulUnimod_self]
  refine integral_congr_ae ?_
  filter_upwards [mellinL2_Omega_ae] with ξ hξ
  rw [hξ]

/-- On the critical line, `ξ` vanishes exactly where `ζ` does. -/
theorem xi_half_line_eq_zero_iff (t : ℝ) :
    GppLogDerivZeroFree.xi (1 / 2 + I * t) = 0 ↔ riemannZeta (1 / 2 + I * t) = 0 := by
  set s : ℂ := 1 / 2 + I * t with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have h0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have h1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre]; norm_num)
  have hz : riemannZeta s = completedRiemannZeta s / Gammaℝ s := riemannZeta_def_of_ne_zero h0
  have hΛ : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by rw [hz]; field_simp
  rw [xi_eq_half_mul h0 h1, hΛ]
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  constructor
  · intro h
    have : (1 / 2 : ℂ) * (s * (s - 1)) * Gammaℝ s ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero h0 h2)) hG
    have h' : ((1 / 2 : ℂ) * (s * (s - 1)) * Gammaℝ s) * riemannZeta s = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left this
  · intro h; rw [h]; ring

/-- **The zeros are the holes of Ω's dilation spectral density.** For real `ξ`, the density
`|ξ(½ + 2πiξ)|²` vanishes iff `ζ(½ + 2πiξ) = 0`. -/
theorem Omega_density_zero_iff (ξ : ℝ) :
    ‖GppLogDerivZeroFree.xi (1 / 2 + 2 * π * I * ξ)‖ ^ 2 = 0 ↔
      riemannZeta (1 / 2 + I * ((2 * π * ξ : ℝ) : ℂ)) = 0 := by
  rw [← xi_half_line_eq_zero_iff, pow_eq_zero_iff (by norm_num), norm_eq_zero]
  have : (1 / 2 : ℂ) + I * ((2 * π * ξ : ℝ) : ℂ) = 1 / 2 + 2 * π * I * ξ := by push_cast; ring
  rw [this]

/-- **Ω is fixed by the shadow fold** (`Φ` is real). -/
theorem Omega_flip : GppPSSTimeFlip.conjL2 Omega = Omega := by
  apply halfLineEquiv.injective
  rw [halfLineEquiv_conjL2]
  unfold Omega
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine Lp.ext ?_
  have h1 := conjLp_ae PhiL2
  have h2 : (PhiL2 : ℝ → ℂ) =ᵐ[volume] fun u => ((Phi u : ℝ) : ℂ) := memLp_Phi.coeFn_toLp
  filter_upwards [h1, h2] with u a b
  rw [a, b]; simp

end GppPolyaPhi

#print axioms GppPolyaPhi.memLp_Phi
#print axioms GppPolyaPhi.mellinL2_Omega_ae
#print axioms GppPolyaPhi.Omega_correlation
#print axioms GppPolyaPhi.xi_half_line_eq_zero_iff
#print axioms GppPolyaPhi.Omega_density_zero_iff
#print axioms GppPolyaPhi.Omega_flip
