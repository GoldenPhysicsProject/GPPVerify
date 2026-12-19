/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import GppVerify.RiemannHypothesis.SewingAdjunctionIndependence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Haar sewing identification: one flow, two poles

`s = Δ` regardless; this is the mechanism layer, at exact scope.

In logarithmic coordinates the archimedean dilation flow is translation
`U t f (x) = f (x + t)`, Haar measure is Lebesgue measure, and reading the
same operator from the other pole is inversion `J f (x) = f (-x)`, with
`J (U t (J f)) = U (-t) f`. The sewing projector `(1 + J) / 2` has no free
weight: it is the fold-even projection, and the Haar pairing is
inversion-invariant.

The identification theorem is the character statement. If the prime
decimation eigenvalues are values `α p = χ (log p)` of one continuous
unitary character `χ` of the archimedean flow — one time dimension, the
same operators at both poles — then `χ t = exp (i τ t)` for one `τ`, so
`α p = p ^ (i τ)` at every prime: `GlobalCompat`. Continuity is the gate
that kills the prime-2 flip; unitarity is the gate that kills the real
`F_θ` shift; reality at two primes then pins `τ = 0`.

Scope, exact. Haar invariance and unitarity alone do not give this:
`flipChar` is locally unitary and admits no `τ`
(`GppSewingAdjunctionIndependence.flip_not_globalCompat`). What is proved
here is that the one-flow identification, stated as continuity of `χ`,
forces the `p ^ (i τ)` form. Constructing the intertwiner that identifies
finite prime decimation with `U (log p)` from the sewing geometry, and
identifying the `e_corr` fiber, are the remaining sewing content; `τ`
itself is not selected by continuity.
-/

open intervalIntegral MeasureTheory

noncomputable section

namespace GppHaarSewing

open GppSewingFormSpec GppSewingAdjunctionIndependence

/-! ### The flow, inversion, and the sewing projector -/

/-- Archimedean dilation flow in logarithmic coordinates: translation. -/
def flow (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (x + t)

/-- Reading from the other pole: inversion in logarithmic coordinates. -/
def inversion (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (-x)

/-- The sewing projector `(1 + J) / 2`: fold-even projection, no free weight. -/
def sewingProjector (f : ℝ → ℂ) : ℝ → ℂ := fun x => (f x + f (-x)) / 2

/-- The same operator read from the other pole is the inverse flow:
`J U t J = U (-t)`. -/
theorem inversion_flow_inversion (t : ℝ) (f : ℝ → ℂ) :
    inversion (flow t (inversion f)) = flow (-t) f := by
  funext x
  simp [inversion, flow]
  ring_nf

/-- The sewing projector lands in the fold-even sector. -/
theorem sewingProjector_even (f : ℝ → ℂ) (x : ℝ) :
    sewingProjector f (-x) = sewingProjector f x := by
  simp [sewingProjector, add_comm]

/-- The sewing projector is idempotent. -/
theorem sewingProjector_idempotent (f : ℝ → ℂ) :
    sewingProjector (sewingProjector f) = sewingProjector f := by
  funext x
  simp [sewingProjector]
  ring

/-- Haar pairing in logarithmic coordinates is inversion-invariant:
the weight read from either pole is the same weight. -/
theorem haar_pairing_inversion (f : ℝ → ℂ) (a : ℝ) :
    (∫ x in (-a)..a, f (-x)) = ∫ x in (-a)..a, f x := by
  rw [integral_comp_neg]
  simp

/-! ### Classification of continuous unitary characters of the flow -/

/-- **Continuous character classification.** A continuous unitary character
of the archimedean flow is `χ t = exp (i τ t)` for one real `τ`. -/
theorem exists_tau_of_continuous_character {χ : ℝ → ℂ}
    (hcont : Continuous χ)
    (hadd : ∀ s t : ℝ, χ (s + t) = χ s * χ t)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1) :
    ∃ τ : ℝ, ∀ t : ℝ, χ t = Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ)) := by
  have h0 : χ 0 = 1 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    have hne : χ 0 ≠ 0 := by
      intro hz
      have hnorm0 := hnorm 0
      rw [hz] at hnorm0
      simp at hnorm0
    exact (mul_eq_left₀ hne).mp h.symm
  -- Choose a window on which `χ` stays near `1`, so its integral is nonzero.
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
  rw [h0] at hδ
  set a : ℝ := δ / 2 with ha
  have ha_pos : 0 < a := by positivity
  have hnear : ∀ x ∈ Set.Icc (0 : ℝ) a, (1 : ℝ) / 2 < (χ x).re := by
    intro x hx
    have hxlt : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      linarith [hx.2]
    have hdist := hδ hxlt
    rw [dist_eq_norm] at hdist
    have hre : |(χ x - 1).re| ≤ ‖χ x - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at hre
    have := (abs_lt.mp (lt_of_le_of_lt hre hdist)).1
    linarith
  set I : ℂ := ∫ x in (0 : ℝ)..a, χ x with hI
  have hI_ne : I ≠ 0 := by
    intro hzero
    have hre : I.re = ∫ x in (0 : ℝ)..a, (χ x).re := by
      rw [hI, intervalIntegral.integral_of_le ha_pos.le,
        intervalIntegral.integral_of_le ha_pos.le]
      exact (integral_re (hcont.intervalIntegrable 0 a).1).symm
    rw [hzero] at hre
    simp only [Complex.zero_re] at hre
    have hge : (1 : ℝ) / 2 * a ≤ ∫ x in (0 : ℝ)..a, (χ x).re := by
      have h := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ : ℝ => (1 : ℝ) / 2) (g := fun x => (χ x).re)
        ha_pos.le intervalIntegrable_const
        ((Complex.continuous_re.comp hcont).intervalIntegrable 0 a)
        (fun x hx => (hnear x hx).le)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    rw [← hre] at hge
    have : (0 : ℝ) < 1 / 2 * a := by positivity
    linarith
  -- `χ t * I` is the sliding-window integral, hence differentiable.
  have hwindow : ∀ t : ℝ, χ t * I = ∫ x in t..(t + a), χ x := by
    intro t
    rw [hI]
    have hshift : (∫ x in t..(t + a), χ x) = ∫ x in (0 : ℝ)..a, χ (t + x) := by
      rw [integral_comp_add_left]
      simp
    rw [hshift, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact (hadd t x).symm
  have hdiff : Differentiable ℝ χ := by
    have hF : Differentiable ℝ (fun t : ℝ => ∫ x in t..(t + a), χ x) := by
      have hF1 : Differentiable ℝ (fun u : ℝ => ∫ x in (0 : ℝ)..u, χ x) := by
        intro u
        exact (integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).differentiableAt
      have h1 : Differentiable ℝ (fun t : ℝ => ∫ x in (0 : ℝ)..(t + a), χ x) := by
        simpa [Function.comp_def] using
          hF1.comp (differentiable_id.add_const a)
      have h2 : Differentiable ℝ (fun t : ℝ => ∫ x in (0 : ℝ)..t, χ x) := by
        intro u
        exact (integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).differentiableAt
      have heq : (fun t : ℝ => ∫ x in t..(t + a), χ x) =
          fun t : ℝ => (∫ x in (0 : ℝ)..(t + a), χ x) - ∫ x in (0 : ℝ)..t, χ x := by
        funext t
        exact (intervalIntegral.integral_interval_sub_left
          (hcont.intervalIntegrable 0 (t + a))
          (hcont.intervalIntegrable 0 t)).symm
      rw [heq]
      exact h1.sub h2
    have : Differentiable ℝ (fun t : ℝ => χ t * I) := by
      simpa [hwindow] using hF
    have hdiv : Differentiable ℝ (fun t : ℝ => (χ t * I) / I) :=
      this.div_const I
    simpa [mul_div_assoc, div_self hI_ne] using hdiv
  -- The derivative is a constant multiple: `χ' = c χ` with `c = χ' 0`.
  have hderiv : ∀ t : ℝ, deriv χ t = deriv χ 0 * χ t := by
    intro t
    have hshift : ∀ s : ℝ, χ (t + s) = χ t * χ s := fun s => hadd t s
    have h1 : deriv (fun s : ℝ => χ (t + s)) 0 = deriv χ t := by
      have hcomp := (hdiff t).hasDerivAt.scomp_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
      simpa [Function.comp_def] using hcomp.deriv
    have h2 : deriv (fun s : ℝ => χ (t + s)) 0 = χ t * deriv χ 0 := by
      rw [show (fun s : ℝ => χ (t + s)) = fun s : ℝ => χ t * χ s from funext hshift]
      rw [deriv_const_mul _ (hdiff 0)]
    rw [h1] at h2
    rw [h2]
    ring
  set c : ℂ := deriv χ 0 with hc
  have hsol : ∀ t : ℝ, χ t = Complex.exp (c * t) := by
    have hexpdiff : Differentiable ℝ
        (fun t : ℝ => Complex.exp (-c * (t : ℂ))) :=
      ((differentiable_const (-c)).mul Complex.differentiable_ofReal).cexp
    have hg : Differentiable ℝ (fun t : ℝ => χ t * Complex.exp (-c * t)) :=
      hdiff.mul hexpdiff
    have hg' : ∀ t : ℝ, deriv (fun t : ℝ => χ t * Complex.exp (-c * t)) t = 0 := by
      intro t
      simp only [← Pi.mul_def]
      rw [deriv_mul (hdiff t) (hexpdiff t)]
      have hexp : deriv (fun t : ℝ => Complex.exp (-c * t)) t =
          -c * Complex.exp (-c * t) := by
        have h := ((hasDerivAt_id t).ofReal_comp.const_mul (-c)).cexp
        simpa [mul_comm] using h.deriv
      rw [hexp, hderiv t]
      ring
    have hconst := is_const_of_deriv_eq_zero hg hg'
    intro t
    have h := hconst t 0
    simp only [h0] at h
    calc χ t = (Complex.exp (-c * t))⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using h)
      _ = Complex.exp (c * t) := by
          rw [← Complex.exp_neg]
          congr 1
          ring
  -- Unitarity forces `c` purely imaginary: `c = i τ`.
  have hcre : c.re = 0 := by
    have h1 : ∀ t : ℝ, Real.exp (t * c.re) = 1 := by
      intro t
      have h := hnorm t
      rw [hsol t, Complex.norm_exp] at h
      have hre : (c * (t : ℂ)).re = t * c.re := by
        simp [Complex.mul_re]
        ring
      rw [hre] at h
      exact h
    by_contra hne
    have h := h1 1
    rw [one_mul] at h
    rw [← Real.exp_zero] at h
    exact hne (Real.exp_injective h)
  refine ⟨c.im, fun t => ?_⟩
  rw [hsol t]
  congr 1
  have hc_eq : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hcre]
  nth_rewrite 1 [hc_eq]
  push_cast
  ring

/-! ### The identification -/

/-- **Haar sewing identification (Item 2 from one flow).** If the prime
decimation eigenvalues are values of one continuous unitary character of
the archimedean flow, they have global compatibility: one `τ` with
`α p = p ^ (i τ)` at every prime. -/
theorem globalCompat_of_continuous_flow_character {χ : ℝ → ℂ} {α : ℕ → ℂ}
    (hcont : Continuous χ)
    (hadd : ∀ s t : ℝ, χ (s + t) = χ s * χ t)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1)
    (hα : ∀ p : ℕ, p.Prime → α p = χ (Real.log p)) :
    ∃ τ : ℝ, GlobalCompat α τ := by
  obtain ⟨τ, hτ⟩ := exists_tau_of_continuous_character hcont hadd hnorm
  exact ⟨τ, fun p hp => by rw [hα p hp, hτ]⟩

/-- **The flip is killed by continuity.** The prime-2 flip character is not
the restriction to prime logarithms of any continuous unitary character of
the flow. -/
theorem flip_not_continuous_flow_character :
    ¬ ∃ χ : ℝ → ℂ, Continuous χ ∧
      (∀ s t : ℝ, χ (s + t) = χ s * χ t) ∧
      (∀ t : ℝ, ‖χ t‖ = 1) ∧
      ∀ p : ℕ, p.Prime → flipChar p = χ (Real.log p) := by
  rintro ⟨χ, hcont, hadd, hnorm, hα⟩
  exact flip_not_globalCompat
    (globalCompat_of_continuous_flow_character hcont hadd hnorm hα)

/-- **The real `F_θ` shift is killed by unitarity.** A continuous unitary
flow character's local coefficient cannot reproduce the `F_θ` coefficient
unless `θ = 0`. -/
theorem theta_eq_zero_of_continuous_flow_character {χ : ℝ → ℂ} {α : ℕ → ℂ}
    (_hcont : Continuous χ)
    (_hadd : ∀ s t : ℝ, χ (s + t) = χ s * χ t)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1)
    (hα : ∀ p : ℕ, p.Prime → α p = χ (Real.log p))
    {p : ℕ} (hp : p.Prime) {θ : ℝ}
    (h : localCoeff (α p) p 1 = thetaCoeff θ p 1) : θ = 0 := by
  apply real_theta_excluded _ hp h
  intro q hq
  rw [hα q hq]
  exact hnorm _

/-- **Reality at two primes pins `τ = 0`.** Given global compatibility,
if the eigenvalues at `3` and `5` are real, then `τ = 0`: the squares are
compatible with parameter `2τ` and equal `1` at `3` and `5`. -/
theorem tau_eq_zero_of_real_at_three_five {α : ℕ → ℂ} {τ : ℝ}
    (h : GlobalCompat α τ) (h3 : (α 3).im = 0) (h5 : (α 5).im = 0) :
    τ = 0 := by
  have hsq : GlobalCompat (fun p => (α p) ^ 2) (2 * τ) := by
    intro p hp
    show (α p) ^ 2 = _
    rw [h p hp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm := globalCompat_localUnitary h
  have hsq3 : (α 3) ^ 2 = 1 := by
    have hnorm3 := hnorm 3 Nat.prime_three
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, h3]
    have h := Complex.sq_norm (α 3)
    rw [hnorm3] at h
    simp [Complex.normSq_apply, h3] at h
    linarith
  have hsq5 : (α 5) ^ 2 = 1 := by
    have hnorm5 := hnorm 5 Nat.prime_five
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, h5]
    have h := Complex.sq_norm (α 5)
    rw [hnorm5] at h
    simp [Complex.normSq_apply, h5] at h
    linarith
  have h2τ := globalCompat_trivial_of_three_five hsq hsq3 hsq5
  linarith

/-- **Packaged identification.** One continuous unitary flow character
gives global compatibility; with reality at `3` and `5` it gives
`α p = 1` at every prime, the level-3 coefficient. -/
theorem haar_sewing_identification {χ : ℝ → ℂ} {α : ℕ → ℂ}
    (hcont : Continuous χ)
    (hadd : ∀ s t : ℝ, χ (s + t) = χ s * χ t)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1)
    (hα : ∀ p : ℕ, p.Prime → α p = χ (Real.log p))
    (h3 : (α 3).im = 0) (h5 : (α 5).im = 0) :
    ∃ τ : ℝ, GlobalCompat α τ ∧ ArchTrivial τ ∧
      ∀ p : ℕ, p.Prime → α p = 1 := by
  obtain ⟨τ, hτ⟩ :=
    globalCompat_of_continuous_flow_character hcont hadd hnorm hα
  have hτ0 : τ = 0 := tau_eq_zero_of_real_at_three_five hτ h3 h5
  exact ⟨τ, hτ, hτ0, fun p hp => levels_two_three hτ hτ0 hp⟩

end GppHaarSewing

end

#print axioms GppHaarSewing.exists_tau_of_continuous_character
#print axioms GppHaarSewing.globalCompat_of_continuous_flow_character
#print axioms GppHaarSewing.flip_not_continuous_flow_character
#print axioms GppHaarSewing.haar_sewing_identification
