/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ArchVacuum
import GppVerify.RiemannHypothesis.FourierPrime
import GppVerify.RiemannHypothesis.ArchimedeanScatteringRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The archimedean scattering operator `S_arch` and its phase derivative `H_arch`

With `a(ξ) = 1/4 − iπξ` and `𝓕h(ξ) = ½ π^{-a(ξ)} Γ(a(ξ))` (`ArchVacuum`), set
`σ(ξ) = 𝓕h(ξ) / 𝓕h(−ξ)`. Since `𝓕h(−ξ) = conj 𝓕h(ξ) ≠ 0`, `σ` is unimodular and
continuous, so `S_arch := Mop σ` is a unitary Fourier multiplier. It commutes with every prime
operator (all are multipliers), and

* **`S_arch (h^∨) = h`** (`Sarch_refl_h`), for the reflected vacuum `h^∨(u) = h(−u)`;
* `σ'(ξ) = −2πi ρ̄(2πξ) σ(ξ)` (`sig_hasDerivAt`), where
  `ρ̄(r) = Re ψ(1/4 + ir/2) − log π = 2 Re (γ_ℝ'/γ_ℝ)(1/2 + ir)` (`rho_eq_gInf`).

The phase derivative `H_arch` is the real multiplier `ρ̄(2π·)`; as an unbounded operator it is
carried in relation form (`HasArch f k`): `𝓕 k = ρ̄(2π·) 𝓕 f` almost everywhere.
-/

noncomputable section

namespace GppArchScattering

open MeasureTheory FourierTransform Complex GppAlphaHalfShift GppFourierMult GppFourierPrime
  GppArchVacuum GppSieveRate

/-- The archimedean scattering symbol `σ(ξ) = 𝓕h(ξ)/𝓕h(−ξ)`. -/
def sig (ξ : ℝ) : ℂ := gam ξ / gam (-ξ)

theorem norm_sig (ξ : ℝ) : ‖sig ξ‖ = 1 := by
  unfold sig
  rw [gam_neg, norm_div, RCLike.norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (gam_ne_zero ξ)

theorem sig_mul_gam_neg (ξ : ℝ) : sig ξ * gam (-ξ) = gam ξ := by
  unfold sig
  have h : gam (-ξ) ≠ 0 := by
    rw [gam_neg]
    exact (map_ne_zero _).mpr (gam_ne_zero ξ)
  field_simp

theorem aex_hasDerivAt (ξ : ℝ) : HasDerivAt aex (-(Complex.I * (Real.pi : ℂ))) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => ((Real.pi * x : ℝ) : ℂ)) (Real.pi : ℂ) ξ := by
    have := ((hasDerivAt_id ξ).const_mul Real.pi).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul Complex.I).const_sub ((1 : ℂ) / 4)
  exact h2

theorem gam_hasDerivAt (ξ : ℝ) : HasDerivAt gam
    (gam ξ * (-(Complex.I * (Real.pi : ℂ)) * (digamma (aex ξ) - (Real.log Real.pi : ℂ)))) ξ := by
  have hre : 0 < (aex ξ).re := by rw [aex_re]; norm_num
  have hΓ : HasDerivAt Complex.Gamma (deriv Complex.Gamma (aex ξ)) (aex ξ) :=
    (Complex.differentiableAt_Gamma _ (fun m h => by
      have := congrArg Complex.re h
      simp at this
      have := (aex_re ξ) ▸ this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).hasDerivAt
  have hbase : (1 / (Real.pi : ℂ)) ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hP : HasDerivAt (fun z : ℂ => (1 / (Real.pi : ℂ)) ^ z)
      ((1 / (Real.pi : ℂ)) ^ aex ξ * Complex.log (1 / (Real.pi : ℂ))) (aex ξ) :=
    (hasDerivAt_id (aex ξ)).const_cpow (Or.inl hbase) |>.congr_deriv (by simp)
  have hG := hP.mul hΓ
  have hc := hG.scomp ξ (aex_hasDerivAt ξ)
  have hc2 := hc.const_mul (1 / 2 : ℂ)
  have hψ : deriv Complex.Gamma (aex ξ) = Complex.Gamma (aex ξ) * digamma (aex ξ) := by
    have hne : Complex.Gamma (aex ξ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
    unfold digamma
    rw [logDeriv_apply]
    field_simp
  have hlog : Complex.log (1 / (Real.pi : ℂ)) = -(Real.log Real.pi : ℂ) := by
    have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_ne_zero.symm
    rw [one_div, Complex.log_inv _ harg, ← Complex.ofReal_log Real.pi_pos.le]
  refine hc2.congr_deriv ?_
  rw [hψ, hlog]
  unfold gam
  simp only [smul_eq_mul]
  ring


theorem deriv_Gamma_conj (s : ℂ) :
    deriv Complex.Gamma (starRingEnd ℂ s) = starRingEnd ℂ (deriv Complex.Gamma s) := by
  have h : (starRingEnd ℂ ∘ Complex.Gamma ∘ starRingEnd ℂ) = Complex.Gamma := by
    funext z
    simp [Function.comp, Complex.Gamma_conj]
  have := congrFun (deriv_conj_conj (𝕜 := ℂ) (f := Complex.Gamma)) (starRingEnd ℂ s)
  rw [h] at this
  simpa [Function.comp] using this

theorem digamma_conj (s : ℂ) : digamma (starRingEnd ℂ s) = starRingEnd ℂ (digamma s) := by
  unfold digamma
  rw [logDeriv_apply, logDeriv_apply, deriv_Gamma_conj, Complex.Gamma_conj, map_div₀]

/-- The real phase-derivative density `ρ̄(2πξ) = Re ψ(1/4 + iπξ) − log π`. -/
def rho (ξ : ℝ) : ℝ := (digamma (aex (-ξ))).re - Real.log Real.pi

theorem sig_hasDerivAt (ξ : ℝ) : HasDerivAt sig (-(2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * sig ξ) ξ := by
  have h1 := gam_hasDerivAt ξ
  have h2 : HasDerivAt (fun x : ℝ => gam (-x))
      (-(gam (-ξ) * (-(Complex.I * (Real.pi : ℂ)) * (digamma (aex (-ξ)) - (Real.log Real.pi : ℂ))))) ξ := by
    have := (gam_hasDerivAt (-ξ)).scomp ξ (hasDerivAt_neg ξ)
    exact this.congr_deriv (by simp)
  have hne : gam (-ξ) ≠ 0 := by
    rw [gam_neg]; exact (map_ne_zero _).mpr (gam_ne_zero ξ)
  have h3 := h1.div h2 hne
  refine h3.congr_deriv ?_
  have hψ : digamma (aex ξ) = starRingEnd ℂ (digamma (aex (-ξ))) := by
    rw [aex_neg, digamma_conj, Complex.conj_conj]
  have hsum : digamma (aex ξ) + digamma (aex (-ξ)) = 2 * ((digamma (aex (-ξ))).re : ℂ) := by
    rw [hψ, add_comm]
    have := Complex.add_conj (digamma (aex (-ξ)))
    rw [this]
    push_cast
    ring
  unfold rho sig
  push_cast
  field_simp
  linear_combination (-(gam ξ)) * hsum

theorem rho_eq (ξ : ℝ) :
    rho ξ = (digamma ((1 / 4 : ℂ) + Complex.I * (Real.pi * ξ : ℝ))).re - Real.log Real.pi := by
  unfold rho aex
  congr 3
  push_cast
  ring

theorem rho_eq' (ξ : ℝ) : rho ξ = (digamma (aex ξ)).re - Real.log Real.pi := by
  unfold rho
  rw [aex_neg, digamma_conj]
  simp

theorem sig_continuous : Continuous sig :=
  continuous_iff_continuousAt.mpr fun ξ => (sig_hasDerivAt ξ).continuousAt

theorem isMult_sig : IsMult sig :=
  isMult_of_cont sig_continuous 1 fun ξ => (norm_sig ξ).le

/-- The archimedean scattering operator `S_arch = F⁻¹ ∘ σ ∘ F`. -/
def Sarch : L2R →L[ℂ] L2R := Mop isMult_sig

theorem Sarch_mul_adjoint : Sarch * ContinuousLinearMap.adjoint Sarch = 1 :=
  by
  unfold Sarch
  rw [adjoint_Mop, Mop_mul, ← Mop_one]
  refine Mop_congr _ _ fun ξ => ?_
  show sig ξ * starRingEnd ℂ (sig ξ) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sig]
  simp

theorem adjoint_Sarch_mul : ContinuousLinearMap.adjoint Sarch * Sarch = 1 := by
  unfold Sarch
  rw [adjoint_Mop, Mop_mul, ← Mop_one]
  refine Mop_congr _ _ fun ξ => ?_
  show starRingEnd ℂ (sig ξ) * sig ξ = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sig]
  simp

/-- `S_arch` is isometric. -/
theorem norm_Sarch (f : L2R) : ‖Sarch f‖ = ‖f‖ := by
  have h := congrArg (fun T : L2R →L[ℂ] L2R => inner ℂ f (T f)) adjoint_Sarch_mul
  simp only [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self] at h
  have h3 : ‖Sarch f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- **Headline 2.** `S_arch h^∨ = h`, for the reflected vacuum `h^∨(u) = h(−u)`. -/
theorem Sarch_refl_h : Sarch (refl hV) = hV := by
  apply Fi.injective
  show Fi (Mop isMult_sig (refl hV)) = Fi hV
  rw [Fi_Mop, Fi_apply, fourier_refl]
  refine Lp.ext ?_
  have h1 := Mult_ae isMult_sig (refl (𝓕 (hV : L2R) : L2R))
  have h2 : ∀ᵐ ξ : ℝ ∂volume, (𝓕 (hV : L2R) : L2R) (-ξ) = gam (-ξ) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae fourier_h
  filter_upwards [h1, refl_ae (𝓕 (hV : L2R) : L2R), h2, fourier_h] with ξ e1 e2 e3 e4
  show ((Mult isMult_sig (refl (𝓕 hV : L2R)) : L2R) : ℝ → ℂ) ξ = ((𝓕 hV : L2R) : ℝ → ℂ) ξ
  rw [e1, e2, e3, e4]
  exact sig_mul_gam_neg ξ

/-- **Identification with the tree.** `ρ̄(2πξ) = 2 Re (γ_ℝ'/γ_ℝ)(1/2 + 2πiξ)`, with
`γ_ℝ'/γ_ℝ = gInf` of `ArchimedeanScatteringRatio.logDeriv_gammaR`. -/
theorem rho_eq_gInf (ξ : ℝ) :
    rho ξ = 2 * (GppArchimedeanScattering.gInf ((1 / 2 : ℂ) + Complex.I * (2 * Real.pi * ξ : ℝ))).re := by
  unfold GppArchimedeanScattering.gInf rho
  have h1 : ((1 / 2 : ℂ) + Complex.I * (2 * Real.pi * ξ : ℝ)) / 2 = aex (-ξ) := by
    unfold aex
    push_cast
    ring
  rw [h1]
  have h2 : (-(1 / 2 : ℂ) * Complex.log Real.pi + 1 / 2 * digamma (aex (-ξ))).re =
      -(1 / 2) * Real.log Real.pi + 1 / 2 * (digamma (aex (-ξ))).re := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
    simp
  rw [h2]
  ring

/-- `H_arch` in relation form: `𝓕 k = ρ̄(2π·) 𝓕 f` almost everywhere. -/
def HasArch (f k : L2R) : Prop :=
  ((Fi k : L2R) : ℝ → ℂ) =ᵐ[volume] fun ξ => (rho ξ : ℂ) * ((Fi f : L2R) : ℝ → ℂ) ξ

/-- `S_arch` commutes with `H_arch`. -/
theorem Sarch_hasArch {f k : L2R} (h : HasArch f k) : HasArch (Sarch f) (Sarch k) := by
  unfold HasArch at h ⊢
  have e1 := Mult_ae isMult_sig (Fi k)
  have e2 := Mult_ae isMult_sig (Fi f)
  filter_upwards [h, e1, e2] with ξ h1 h2 h3
  show ((Fi (Mop isMult_sig k) : L2R) : ℝ → ℂ) ξ = _
  rw [Fi_Mop, h2, h1]
  show _ = (rho ξ : ℂ) * ((Fi (Mop isMult_sig f) : L2R) : ℝ → ℂ) ξ
  rw [Fi_Mop, h3]
  ring

theorem Sarch_comm_S {p : ℕ+} (hp : 1 < (p : ℕ)) :
    Sarch * GppScattAdjoint.S p = GppScattAdjoint.S p * Sarch := by
  unfold Sarch
  rw [GppFourierPrime.S_eq_Mop hp]
  exact Mop_comm _ _

theorem Sarch_comm_SM (M : ℕ) : Sarch * GppScattProduct.SM M = GppScattProduct.SM M * Sarch := by
  unfold Sarch
  rw [GppFourierPrime.SM_eq_Mop]
  exact Mop_comm _ _

theorem Sarch_comm_EM (M : ℕ) : Sarch * GppScattProduct.EM M = GppScattProduct.EM M * Sarch := by
  unfold Sarch
  rw [GppFourierPrime.EM_eq_Mop]
  exact Mop_comm _ _

theorem Sarch_comm_PM (M : ℕ) : Sarch * GppCommStabLag.PM M = GppCommStabLag.PM M * Sarch := by
  unfold Sarch
  rw [GppFourierPrime.PM_eq_Mop]
  exact Mop_comm _ _

end GppArchScattering
