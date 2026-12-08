/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.LatticeShadowUnitary
import GppVerify.RiemannHypothesis.LatticeShadowPrimeDelay

/-!
# The time delay is the derivative of the scattering phase

`phi Δ = Λ(2 − Δ)/Λ(Δ)` (`GppLatticeShadowUnitary.phi`, `Λ` Mathlib's completed zeta) has modulus one on
`Re Δ = 1` (`norm_phi_eq_one`). This module states the delay identity for it in terms of
`logDeriv Λ`.

* `phi_eq_eisenstein`: `phi` is the global spherical Eisenstein coefficient (`eisensteinCoeff`).
* `phi_line_ne_zero`: `phi (1 + iτ) ≠ 0`.
* `phi_line_logDeriv`: for `τ ≠ 0`,
  `d/dτ φ(1 + iτ) / φ(1 + iτ) = −i (Λ'/Λ(1 − iτ) + Λ'/Λ(1 + iτ))`, from `lattice_line_hasDerivAt`.
* `phase_deriv_eq_neg_delay`: if `φ(1 + it) = e^{iθ(t)}` with `θ` differentiable at `τ ≠ 0`, then
  `θ'(τ) = −(Λ'/Λ(1 − iτ) + Λ'/Λ(1 + iτ))`. The theorem takes the two hypotheses `hθ : HasDerivAt θ θ' τ`
  and `hφ : ∀ t, φ(1 + it) = e^{iθ(t)}`.

No `sorry`, no axiom.
-/

open Complex

namespace GppLatticeShadowPhase

open GppLatticeShadowUnitary GppLatticeShadow

lemma phi_eq_eisenstein (Δ : ℂ) : phi Δ = GppEisenstein.eisensteinCoeff Δ := by
  unfold phi
  rw [GppEisenstein.eisensteinCoeff_eq_shadow_ratio]

lemma phi_line_ne_zero (τ : ℝ) : phi (1 + τ * I) ≠ 0 := by
  have h : ‖phi (1 + τ * I)‖ = 1 := norm_phi_eq_one (by simp)
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

/-- **The time delay is the logarithmic derivative of the scattering phase.** For `τ ≠ 0`,
`d/dτ φ(1 + iτ) / φ(1 + iτ) = −i (Λ'/Λ(1 − iτ) + Λ'/Λ(1 + iτ))`. -/
theorem phi_line_logDeriv {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (fun t : ℝ => phi (1 + t * I)) τ / phi (1 + τ * I) =
      -I * (logDeriv completedRiemannZeta (1 - τ * I) + logDeriv completedRiemannZeta (1 + τ * I)) := by
  have hfun : (fun t : ℝ => phi (1 + t * I)) = fun t : ℝ => GppEisenstein.eisensteinCoeff (1 + t * I) := by
    funext t; exact phi_eq_eisenstein _
  have hd := lattice_line_hasDerivAt τ hτ
  rw [hfun, hd.deriv, ← phi_eq_eisenstein]
  have hne := phi_line_ne_zero τ
  rw [div_eq_iff hne]
  simp only [logDeriv_apply, lamLog]
  ring

/-- **`θ' = −D`.** If `φ(1 + it) = e^{iθ(t)}` with `θ` differentiable at `τ ≠ 0`, then
`θ'(τ) = −(Λ'/Λ(1 − iτ) + Λ'/Λ(1 + iτ))`. -/
theorem phase_deriv_eq_neg_delay {θ : ℝ → ℝ} {θ' τ : ℝ} (hτ : τ ≠ 0)
    (hθ : HasDerivAt θ θ' τ) (hφ : ∀ t : ℝ, phi (1 + t * I) = Complex.exp (θ t * I)) :
    (θ' : ℂ) = -(lamLog (1 - τ * I) + lamLog (1 + τ * I)) := by
  have hfun : (fun t : ℝ => phi (1 + t * I)) = fun t : ℝ => Complex.exp ((θ t : ℂ) * I) :=
    funext hφ
  have hc : HasDerivAt (fun t : ℝ => Complex.exp ((θ t : ℂ) * I))
      (Complex.exp ((θ τ : ℂ) * I) * ((θ' : ℂ) * I)) τ := by
    have h1 : HasDerivAt (fun t : ℝ => (θ t : ℂ)) (θ' : ℂ) τ := hθ.ofReal_comp
    exact ((h1.mul_const I).cexp)
  have key := phi_line_logDeriv hτ
  rw [hfun, hc.deriv, hφ τ] at key
  simp only [logDeriv_apply] at key
  have hne : Complex.exp ((θ τ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_div_cancel_left₀ _ hne] at key
  have : (θ' : ℂ) * I = -I * (lamLog (1 - τ * I) + lamLog (1 + τ * I)) := by
    simpa [lamLog] using key
  have hI : I ≠ 0 := Complex.I_ne_zero
  apply mul_right_cancel₀ hI
  rw [this]; ring

end GppLatticeShadowPhase

#print axioms GppLatticeShadowPhase.phi_eq_eisenstein
#print axioms GppLatticeShadowPhase.phi_line_ne_zero
#print axioms GppLatticeShadowPhase.phi_line_logDeriv
#print axioms GppLatticeShadowPhase.phase_deriv_eq_neg_delay
