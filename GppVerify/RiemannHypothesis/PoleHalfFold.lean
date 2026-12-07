/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ArchimedeanIdentification
import GppVerify.RiemannHypothesis.EdgeLineFold
import GppVerify.RiemannHypothesis.AbelPoleDelta
import GppVerify.RiemannHypothesis.CauchyOneFourier

/-!
# The pole half of the fold: Weil's pole term in frequency form

The pole half of the `e_corr` assembly. `GppEdgeLineFold.poleIntegral_foldMap` gives, in u-space,
`poleTerm (foldMap g) = ∫ g + ∫ g e^{-|u|}`: the lattice's `δ`-pole plus one Cauchy term. This module
reads both pieces in frequency space, for `g` in the test class with `ĝ = hline g`:

* `integral_mul_exp_neg_abs`: `∫ g e^{-|u|} = (1/2π) ∫ ĝ(r) · 2/(1 + r²) dr`. Proof: Fourier inversion
  of `g` (`GppArchimedeanId.inversion`), Fubini, and `GppCauchyFourier.cauchy_one_fourier`.
* `hline_zero`: `ĝ(0) = ∫ g`; so the `δ`-pole is the Abel limit of
  `(1/2π) ∫ ĝ(r) · 2σ/(σ² + r²) dr` as `σ → 0⁺` (`GppAbelDelta.abel_pole_delta_explicit`, with `ĝ`
  continuous and bounded).
* `poleTerm_foldMap_abel`: the two together,
  `poleTerm (foldMap g) = lim_{σ→0⁺} (1/2π) ∫ ĝ(r) (2σ/(σ² + r²) + 2/(1 + r²)) dr`.

Not here: the archimedean half (`GppArchimedeanEdge`), the lattice side `Q_lattice`, and the assembly
against `weilForm`. No `sorry`, no axiom.
-/

open Complex Set MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId GppExplicitFormulaE1

namespace GppPoleHalf

/-- `ĝ(0) = ∫ g`. -/
lemma hline_zero (g : ℝ → ℝ) : hline g 0 = ((∫ u : ℝ, g u : ℝ) : ℂ) := by
  unfold hline spectralTransform
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp

/-- `ĝ` is bounded. -/
lemma hline_bounded {g : ℝ → ℝ} (hg : IsTestFunction g) : ∃ M : ℝ, ∀ r, ‖hline g r‖ ≤ M := by
  obtain ⟨C0, hC0⟩ := spectralTransform_decay hg (1 / 2) 0
  refine ⟨C0, fun r => ?_⟩
  have h0 := hC0 r
  have e : (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.I) = (1 / 2 : ℂ) + (r : ℂ) * Complex.I := by
    push_cast; ring
  rw [e] at h0
  change |r| ^ 0 * ‖hline g r‖ ≤ C0 at h0
  simpa using h0

/-- **The Cauchy term in frequency form.** `∫ g e^{-|u|} = (1/2π) ∫ ĝ(r) · 2/(1 + r²) dr`. -/
theorem integral_mul_exp_neg_abs {g : ℝ → ℝ} (hg : IsTestFunction g) :
    ((∫ u : ℝ, g u * Real.exp (-|u|) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ r : ℝ, hline g r * ((2 / (1 + r ^ 2) : ℝ) : ℂ) := by
  set f : ℝ → ℝ → ℂ := fun u r =>
    (Real.exp (-|u|) : ℂ) * Complex.exp (-(Complex.I * r * u)) * hline g r with hf
  have hcont : Continuous (Function.uncurry f) := by
    have hh : Continuous (hline g) := hline_continuous hg
    simp only [hf]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.abs.neg))).mul (Complex.continuous_exp.comp (by fun_prop))).mul
      (hh.comp continuous_snd)
  have hint : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => Real.exp (-|p.1|) * ‖hline g p.2‖) (volume.prod volume) :=
      Integrable.mul_prod (f := fun u : ℝ => Real.exp (-|u|)) (g := fun r : ℝ => ‖hline g r‖)
        GppCauchyFourier.integrable_exp_neg_abs (hline_integrable hg).norm
    refine hb.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [hf, Function.uncurry, norm_mul, Complex.norm_exp]
    have : (-(Complex.I * (p.2 : ℂ) * (p.1 : ℂ))).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  -- the inner `r`-integral: Fourier inversion of `g`
  have hinv : ∀ u : ℝ, ((g u * Real.exp (-|u|) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ r : ℝ, f u r := by
    intro u
    have h1 := inversion hg u
    have e : ∀ r : ℝ, f u r = (Real.exp (-|u|) : ℂ) *
        (Complex.exp (-(Complex.I * r * u)) * hline g r) := fun r => by simp only [hf]; ring
    simp_rw [e]
    rw [integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc, ← h1]
    push_cast; ring
  have hLHS : ((∫ u : ℝ, g u * Real.exp (-|u|) : ℝ) : ℂ) =
      ∫ u : ℝ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ r : ℝ, f u r := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hinv)
  rw [hLHS, integral_const_mul, integral_integral_swap hint]
  congr 1
  have hrow : ∀ r : ℝ, ∫ u : ℝ, f u r = hline g r * ((2 / (1 + r ^ 2) : ℝ) : ℂ) := by
    intro r
    have h2 := GppCauchyFourier.cauchy_one_fourier (-r)
    have e : ∀ u : ℝ, f u r = hline g r * ((Real.exp (-|u|) : ℂ) *
        Complex.exp (((-r * u : ℝ) : ℂ) * Complex.I)) := fun u => by
      simp only [hf]; push_cast; ring_nf
    simp_rw [e]
    rw [integral_const_mul, h2]
    congr 2
    ring
  exact integral_congr_ae (Filter.Eventually.of_forall hrow)

/-- **The pole term of the folded test function, in frequency form with the Abel regularization.**
`poleTerm (foldMap g) = lim_{σ→0⁺} (1/2π) ∫ ĝ(r) (2σ/(σ² + r²) + 2/(1 + r²)) dr`: the Abel-regularized
`δ`-pole (`→ ĝ(0) = ∫ g`) plus the Cauchy term (`= ∫ g e^{-|u|}`). -/
theorem poleTerm_foldMap_abel {g : ℝ → ℝ} (hg : IsTestFunction g) :
    Tendsto (fun σ : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ r : ℝ, hline g r * ((2 * σ / (σ ^ 2 + r ^ 2) + 2 / (1 + r ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((GppArithmeticReflection.poleTerm (GppEdgeLineFold.foldMap g) : ℝ) : ℂ))) := by
  have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hgi' : Integrable (fun u : ℝ => g u * Real.exp (-|u|)) :=
    (hg.1.continuous.mul (Real.continuous_exp.comp continuous_abs.neg)).integrable_of_hasCompactSupport
      (hg.2.mul_right)
  have hpole : GppArithmeticReflection.poleTerm (GppEdgeLineFold.foldMap g) =
      (∫ u : ℝ, g u) + ∫ u : ℝ, g u * Real.exp (-|u|) := by
    unfold GppArithmeticReflection.poleTerm
    exact GppEdgeLineFold.poleIntegral_foldMap hgi hgi'
  obtain ⟨M, hM⟩ := hline_bounded hg
  have hAbel := GppAbelDelta.abel_pole_delta_explicit (hline_continuous hg) hM
  rw [hline_zero] at hAbel
  have hconst : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ r : ℝ, hline g r * ((2 / (1 + r ^ 2) : ℝ) : ℂ) =
      ((∫ u : ℝ, g u * Real.exp (-|u|) : ℝ) : ℂ) := (integral_mul_exp_neg_abs hg).symm
  have hlim := hAbel.add (tendsto_const_nhds (x := ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ r : ℝ, hline g r * ((2 / (1 + r ^ 2) : ℝ) : ℂ)))
  rw [hconst] at hlim
  have htarget : (((∫ u : ℝ, g u : ℝ) : ℂ) + ((∫ u : ℝ, g u * Real.exp (-|u|) : ℝ) : ℂ)) =
      ((GppArithmeticReflection.poleTerm (GppEdgeLineFold.foldMap g) : ℝ) : ℂ) := by
    rw [hpole]; push_cast; ring
  rw [htarget] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
  have hσ' : (0 : ℝ) < σ := hσ
  -- split the integral
  have hbdd : ∀ φ : ℝ → ℝ, Continuous φ → (∀ r, |φ r| ≤ 2 / σ + 2) →
      Integrable (fun r : ℝ => hline g r * ((φ r : ℝ) : ℂ)) := by
    intro φ hφ hB
    have h := (hline_integrable hg).mul_bdd (c := 2 / σ + 2)
      (Complex.continuous_ofReal.comp hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by simpa [Complex.norm_real, Real.norm_eq_abs] using hB r)
    exact h
  have hc1 : Continuous (fun r : ℝ => 2 * σ / (σ ^ 2 + r ^ 2)) := by
    have hne : ∀ r : ℝ, σ ^ 2 + r ^ 2 ≠ 0 := fun r => by positivity
    exact continuous_const.div (by fun_prop) hne
  have hc2 : Continuous (fun r : ℝ => 2 / (1 + r ^ 2)) := by
    have hne : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r => by positivity
    exact continuous_const.div (by fun_prop) hne
  have hb1 : ∀ r : ℝ, |2 * σ / (σ ^ 2 + r ^ 2)| ≤ 2 / σ + 2 := by
    intro r
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : 0 < σ := hσ'
    have h2 : 2 / σ * σ = 2 := by field_simp
    nlinarith [sq_nonneg r, sq_nonneg σ, mul_pos this this, h2]
  have hb2 : ∀ r : ℝ, |2 / (1 + r ^ 2)| ≤ 2 / σ + 2 := by
    intro r
    rw [abs_of_nonneg (by positivity)]
    have h1 : 2 / (1 + r ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r]
    have : 0 ≤ 2 / σ := by positivity
    linarith
  have hI1 := hbdd _ hc1 hb1
  have hI2 := hbdd _ hc2 hb2
  have e : ∀ r : ℝ, hline g r * ((2 * σ / (σ ^ 2 + r ^ 2) + 2 / (1 + r ^ 2) : ℝ) : ℂ) =
      hline g r * ((2 * σ / (σ ^ 2 + r ^ 2) : ℝ) : ℂ) + hline g r * ((2 / (1 + r ^ 2) : ℝ) : ℂ) := by
    intro r; push_cast; ring
  simp_rw [e]
  rw [integral_add hI1 hI2, mul_add, hconst]
  push_cast
  ring

end GppPoleHalf

#print axioms GppPoleHalf.integral_mul_exp_neg_abs
#print axioms GppPoleHalf.poleTerm_foldMap_abel
