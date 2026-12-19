/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LogDerivativeFinite
import Mathlib.Tactic

/-!
# Scattering phase, finite layer

`s = Δ` regardless; mechanism layer. Total scattering phase is
archimedean phase plus prime phase. On the equator both are
tempered, the total is tempered, and zeros are where total
phase crosses the sewing condition. Off the equator the prime
modulus moves, total scattering is non-unitary, and the
`F_θ` control breaks exactly there.
-/

noncomputable section

namespace GppScatteringPhase

open GppPhaseAdditivity GppPrimeDefectEigen

/-- Archimedean phase at ordinate `γ`, recorded through a real
phase angle `θ`. -/
def archPhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

theorem archPhase_tempered (θ : ℝ) :
    Tempered (archPhase θ) := by
  unfold Tempered archPhase
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- Total finite scattering amplitude: archimedean times prime
product. -/
def totalScattering (S : Finset ℕ) (θ γ : ℝ) : ℂ :=
  archPhase θ * ∏ p ∈ S, primePhase p γ

/-- Total scattering on the equator is tempered: unitary
scattering, finite form. -/
theorem totalScattering_tempered (S : Finset ℕ) (θ γ : ℝ) :
    Tempered (totalScattering S θ γ) := by
  unfold Tempered totalScattering
  rw [norm_mul]
  have h1 := archPhase_tempered θ
  have h2 := prod_primePhase_tempered S γ
  unfold Tempered at h1 h2
  rw [h1, h2, mul_one]

/-- Sewing condition: total phase equals one. Zeros are the
ordinates where archimedean and prime phases cancel. -/
def SewingCondition (S : Finset ℕ) (θ γ : ℝ) : Prop :=
  totalScattering S θ γ = 1

/-- At a sewing point the prime product is the inverse
archimedean phase: exact cancellation. -/
theorem prime_eq_inv_arch_of_sewing {S : Finset ℕ} {θ γ : ℝ}
    (h : SewingCondition S θ γ) :
    ∏ p ∈ S, primePhase p γ = (archPhase θ)⁻¹ := by
  unfold SewingCondition totalScattering at h
  have hne : archPhase θ ≠ 0 := by
    unfold archPhase
    exact Complex.exp_ne_zero _
  field_simp at h ⊢
  rw [mul_comm] at h
  exact h

end GppScatteringPhase

end

#print axioms GppScatteringPhase.totalScattering_tempered
#print axioms GppScatteringPhase.prime_eq_inv_arch_of_sewing
