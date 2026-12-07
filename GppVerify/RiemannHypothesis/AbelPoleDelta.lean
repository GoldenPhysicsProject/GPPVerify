/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.CauchyKernelConvolution

/-!
# The Abel pole delta: the Poisson kernel is an approximate identity

For `g` continuous and bounded, `∫ κ_σ(τ) g(τ) dτ → g(0)` as `σ → 0⁺`, where
`κ_σ(τ) = (σ/π)/(σ² + τ²)` is the Cauchy kernel of `GppCauchyConvolution`. In the explicit form of
the Weil pairing this is `(1/2π) ∫ g(τ) · 2σ/(σ² + τ²) dτ → g(0)`
(`abel_pole_delta_explicit`).

## Proof

The substitution `τ = σ s` (`integral_kappa_smul_scale`, from `kappa σ (σ s) = σ⁻¹ κ_1(s)`) turns
the integral into `∫ κ_1(s) g(σ s) ds`, whose integrand is dominated by `M κ_1(s)` and converges
pointwise to `κ_1(s) g(0)`; dominated convergence and `∫ κ_1 = 1` finish.
-/

open MeasureTheory Filter Topology Real GppCauchyConvolution

namespace GppAbelDelta

lemma kappa_scale {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : kappa σ (σ * s) = σ⁻¹ * kappa 1 s := by
  unfold kappa
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : σ ^ 2 + (σ * s) ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) ^ 2 + s ^ 2 ≠ 0 := by positivity
  field_simp

/-- Change of variables `τ = σ s`: `∫ κ_σ(τ) g(τ) dτ = ∫ κ_1(s) g(σ s) ds`. -/
lemma integral_kappa_smul_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (g : ℝ → E) :
    ∫ τ, kappa σ τ • g τ = ∫ s, kappa 1 s • g (σ * s) := by
  have h := Measure.integral_comp_mul_left (fun τ : ℝ => kappa σ τ • g τ) σ
  have e : ∀ s : ℝ, kappa σ (σ * s) • g (σ * s) = σ⁻¹ • (kappa 1 s • g (σ * s)) := by
    intro s; rw [kappa_scale hσ, mul_smul]
  simp_rw [e] at h
  rw [integral_smul, abs_of_pos (inv_pos.2 hσ)] at h
  exact (smul_right_injective E (inv_pos.2 hσ).ne' h).symm


lemma continuous_kappa {a : ℝ} (ha : 0 < a) : Continuous (kappa a) := by
  unfold kappa
  have h : ∀ x : ℝ, a ^ 2 + x ^ 2 ≠ 0 := fun x => by positivity
  exact continuous_const.div (by fun_prop) h

/-- **The Poisson (Abel) kernel is an approximate identity.** For `g` continuous and bounded,
`∫ κ_σ(τ) g(τ) dτ → g(0)` as `σ → 0⁺`. -/
theorem abel_pole_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun σ : ℝ => ∫ τ, kappa σ τ • g τ) (𝓝[>] 0) (𝓝 (g 0)) := by
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∫ τ, kappa σ τ • g τ = ∫ s, kappa 1 s • g (σ * s) :=
    eventually_nhdsWithin_of_forall fun σ hσ => integral_kappa_smul_scale hσ g
  have hlim : Tendsto (fun σ : ℝ => ∫ s, kappa 1 s • g (σ * s)) (𝓝[>] 0)
      (𝓝 (∫ s, kappa 1 s • g 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => M * kappa 1 s) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun σ =>
        ((continuous_kappa one_pos).smul (hg.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun σ => ae_of_all _ fun s => ?_
      rw [norm_smul, Real.norm_of_nonneg (kappa_pos one_pos s).le]
      have := hM (σ * s)
      have h0 := (kappa_pos one_pos s).le
      nlinarith
    · exact (integrable_kappa one_pos).const_mul M
    · refine ae_of_all _ fun s => ?_
      have hc : Continuous (fun σ : ℝ => g (σ * s)) := hg.comp (continuous_id.mul continuous_const)
      have h1 : Tendsto (fun σ : ℝ => g (σ * s)) (𝓝[>] 0) (𝓝 (g 0)) := by
        have := hc.tendsto 0
        simp only [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa [mul_comm] using h1.const_smul (kappa 1 s)
  have hval : ∫ s, kappa 1 s • g 0 = g 0 := by
    rw [integral_smul_const, integral_kappa one_pos, one_smul]
  rw [hval] at hlim
  exact hlim.congr' (hev.mono fun σ h => h.symm)


/-- The Abel pole delta in the explicit form used by the Weil pairing: for `g : ℝ → ℂ` continuous
and bounded, `(1/2π) ∫ g(τ) · 2σ/(σ² + τ²) dτ → g(0)` as `σ → 0⁺`. -/
theorem abel_pole_delta_explicit {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun σ : ℝ => (1 / (2 * π : ℝ) : ℂ) * ∫ τ : ℝ, g τ * ((2 * σ / (σ ^ 2 + τ ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (g 0)) := by
  refine (abel_pole_delta hg hM).congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have hσ' : (0 : ℝ) < σ := hσ
  have h : σ ^ 2 + τ ^ 2 ≠ 0 := by positivity
  simp only [Complex.real_smul]
  unfold kappa
  push_cast
  field_simp

end GppAbelDelta

#print axioms GppAbelDelta.abel_pole_delta
#print axioms GppAbelDelta.abel_pole_delta_explicit
