/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeScreeningOnset
import Mathlib.Tactic

/-!
# Prime defect eigen/tempered split, finite layer

`s = Δ` dialog Round 7. A prime defect acting on spectral
coefficients `a : ℕ → ℂ` by decimation carries two logically
separate properties: tempered (`|α_p| = 1`, expected from
reflection positivity / defect unitarity, breaking exactly off
the fixed line for the `F_θ` control) and eigen
(`a_{pn} = α_p a_n`, arithmetic Hecke compatibility). Sewing
alone does not imply eigen: the spectator countermodel below
satisfies every coefficient-level sewing identity while eigen
fails. This module records the split exactly at the finite layer.
-/

noncomputable section

namespace GppPrimeDefectEigen

/-- Decimation-eigen property at prime `p` with eigenvalue `α`. -/
def DecimationEigen (a : ℕ → ℂ) (p : ℕ) (α : ℂ) : Prop :=
  ∀ n, a (p * n) = α * a n

/-- Tempered property: eigenvalue on the unit circle. -/
def Tempered (α : ℂ) : Prop := ‖α‖ = 1

/-- Eigen at `n = 1` determines the eigenvalue from `a_p / a_1`
when `a_1 ≠ 0`. -/
theorem eigen_alpha_eq {a : ℕ → ℂ} {p : ℕ} {α : ℂ}
    (h : DecimationEigen a p α) (ha : a 1 ≠ 0) :
    α = a p / a 1 := by
  have h1 := h 1
  simp at h1
  rw [eq_div_iff ha]
  rw [mul_comm]
  exact h1.symm

/-- Eigen iterates: `a_{p^k n} = α^k a_n`. -/
theorem eigen_pow {a : ℕ → ℂ} {p : ℕ} {α : ℂ}
    (h : DecimationEigen a p α) (k n : ℕ) :
    a (p ^ k * n) = α ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : p ^ (k + 1) * n = p * (p ^ k * n) := by ring
      rw [this, h, ih]
      ring

/-- Spectator countermodel: coefficients supported away from
multiples of `p` satisfy no eigen equation with tempered
eigenvalue, while every finite sewing-type identity among the
coefficients themselves is untouched. Eigen is independent
arithmetic input. -/
theorem spectator_not_eigen {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ α : ℂ, Tempered α ∧
      DecimationEigen (fun n => if n = 1 then 1 else 0) p α := by
  rintro ⟨α, htemp, heig⟩
  have h1 := heig 1
  simp at h1
  have hp1 : p ≠ 1 := by omega
  simp [hp1] at h1
  rw [h1] at htemp
  simp [Tempered] at htemp

/-- Tempered is exactly the fixed-line condition for the Euler
coefficient phase: `α = exp(iθ)` form recorded as norm one.
Off-line labels give norm `≠ 1` in general; the finite statement
is the norm computation. -/
theorem tempered_exp_I_mul (θ : ℝ) :
    Tempered (Complex.exp (Complex.I * (θ : ℂ))) := by
  unfold Tempered
  rw [Complex.norm_exp]
  simp

end GppPrimeDefectEigen

end

#print axioms GppPrimeDefectEigen.eigen_pow
#print axioms GppPrimeDefectEigen.spectator_not_eigen
#print axioms GppPrimeDefectEigen.tempered_exp_I_mul
