/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ArchScattering

/-!
# Summary: the Fourier phase identity for the prime and archimedean scattering operators

On `L²(ℝ)` with `F = Lp.fourierTransformₗᵢ ℝ ℂ`, `𝓕f(ξ) = ∫ e^{-2πiξu} f(u) du`, and the translation
`(τ_c f)(u) = f(u + c)`:

1. `fourier_shift`: `F τ_c = e^{2πicξ} F`.
2. `prime_multiplier`: `S_p = F⁻¹ Ŝ_p F` with `Ŝ_p(ξ) = (1 − p^{-1/2−2πiξ})/(1 − p^{-1/2+2πiξ})`,
   `|Ŝ_p| = 1`.
3. `product_multipliers`: `S_M^{pr}`, `E_M`, `P_M^{lag}` are the multipliers of the pointwise product
   and sum of the prime symbols.
4. `vacuum_fourier`: `𝓕h(ξ) = ½ π^{-a(ξ)} Γ(a(ξ))`, `a(ξ) = 1/4 − iπξ`, for the vacuum
   `h(u) = e^{u/2} e^{-π e^{2u}} = V g₁`; it is nonvanishing and `𝓕h(−ξ) = conj 𝓕h(ξ)`.
5. `arch_scattering`: `σ = 𝓕h(ξ)/𝓕h(−ξ)` is unimodular, `S_arch = F⁻¹ σ F` is unitary and
   **`S_arch h^∨ = h`**.
6. `phase_derivative`: `σ'(ξ) = −2πi ρ̄(2πξ) σ(ξ)` with
   `ρ̄(2πξ) = Re ψ(1/4 + iπξ) − log π = 2 Re (γ_ℝ'/γ_ℝ)(1/2 + 2πiξ)`.
7. `arch_commutes`: `S_arch` commutes with `S_p`, `S_M^{pr}`, `E_M`, `P_M^{lag}` and with `H_arch`
   (relation form `HasArch`).

Everything is a statement about bounded operators and a.e.-defined symbols; `H_arch` is carried as the
relation `HasArch`, and no closedness or self-adjointness of any unbounded operator is asserted.
-/

noncomputable section

namespace GppFourierScattSummary

open MeasureTheory GppFourierMult GppFourierPrime GppArchVacuum GppArchScattering
  GppScattAdjoint GppScattProduct GppCommStabLag

theorem fourier_shift (c : ℝ) (f : GppAlphaHalfShift.L2R) :
    (FourierTransform.fourier (GppAlphaHalfShift.shift c f : GppAlphaHalfShift.L2R) :
        GppAlphaHalfShift.L2R) =
      Mult (isMult_phase c) (FourierTransform.fourier f : GppAlphaHalfShift.L2R) :=
  GppFourierMult.fourier_shift c f

theorem prime_multiplier {p : ℕ+} (hp : 1 < (p : ℕ)) :
    S p = Mop (isMult_sS hp) ∧ ∀ ξ, ‖sS p ξ‖ = 1 :=
  ⟨S_eq_Mop hp, norm_sS hp⟩

theorem product_multipliers (M : ℕ) :
    SM M = Mop (isMult_slSym _ (primes_gt_one M)) ∧
    EM M = Mop (isMult_rlSym _ (primes_gt_one M)) ∧
    PM M = Mop (isMult_plSym _ (primes_gt_one M)) :=
  ⟨SM_eq_Mop M, EM_eq_Mop M, PM_eq_Mop M⟩

theorem vacuum_fourier :
    (((FourierTransform.fourier (GppSieveRate.hV : GppAlphaHalfShift.L2R) :
        GppAlphaHalfShift.L2R) : ℝ → ℂ) =ᵐ[volume] gam) ∧ (∀ ξ, gam ξ ≠ 0) ∧
      ∀ ξ, gam (-ξ) = starRingEnd ℂ (gam ξ) :=
  ⟨fourier_h, gam_ne_zero, gam_neg⟩

theorem arch_scattering :
    (∀ ξ, ‖sig ξ‖ = 1) ∧
      ContinuousLinearMap.adjoint Sarch * Sarch = 1 ∧
      Sarch * ContinuousLinearMap.adjoint Sarch = 1 ∧
      Sarch (refl GppSieveRate.hV) = GppSieveRate.hV :=
  ⟨norm_sig, adjoint_Sarch_mul, Sarch_mul_adjoint, Sarch_refl_h⟩

theorem phase_derivative (ξ : ℝ) :
    HasDerivAt sig (-(2 * Real.pi : ℂ) * Complex.I * (rho ξ : ℂ) * sig ξ) ξ ∧
      rho ξ = 2 * (GppArchimedeanScattering.gInf
        ((1 / 2 : ℂ) + Complex.I * (2 * Real.pi * ξ : ℝ))).re :=
  ⟨sig_hasDerivAt ξ, rho_eq_gInf ξ⟩

theorem arch_commutes :
    (∀ {p : ℕ+}, 1 < (p : ℕ) → Sarch * S p = S p * Sarch) ∧
    (∀ M, Sarch * SM M = SM M * Sarch) ∧ (∀ M, Sarch * EM M = EM M * Sarch) ∧
    (∀ M, Sarch * PM M = PM M * Sarch) ∧
    (∀ {f k : GppAlphaHalfShift.L2R}, HasArch f k → HasArch (Sarch f) (Sarch k)) :=
  ⟨fun hp => Sarch_comm_S hp, Sarch_comm_SM, Sarch_comm_EM, Sarch_comm_PM,
    fun h => Sarch_hasArch h⟩

end GppFourierScattSummary
