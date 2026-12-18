/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SDirectIntegralTie
import Mathlib.Tactic

/-!
# Prime screening onset, finite layer

`s = Δ` lane. Prime screening charges sit at positions `log p`;
the first is `log 2`, matching the `e_corr` annihilator onset
(`cos` annihilator for `v ≥ log 2`). The Euler factor at a prime
contributes the screening coefficient `p^{-κ}` at label `κ`, and
on the fixed line `κ = 1/2 + iτ` its modulus is `p^{-1/2}`,
independent of `τ`: screening strength is set by the fold, phase
by the ordinate. The full screening sum reconstructing
`-ζ'/ζ` is the sewing datum; this module is the exact finite
layer of positions, onset, and coefficients.
-/

noncomputable section

namespace GppPrimeScreeningOnset

open GppWittVirasoro

/-- Screening position of prime `p`: `log p`. -/
def screeningPos (p : ℕ) : ℝ := Real.log p

/-- First screening position is `log 2`. -/
theorem screeningPos_two : screeningPos 2 = Real.log 2 := rfl

/-- Every prime screening sits at or past the onset `log 2`. -/
theorem screeningPos_ge_onset {p : ℕ} (hp : Nat.Prime p) :
    Real.log 2 ≤ screeningPos p :=
  GppSDirectIntegralTie.log_two_le_log_prime hp

/-- No screening below onset: positions in `[0, log 2)` carry no
prime. -/
theorem no_screening_below_onset {p : ℕ} (hp : Nat.Prime p) :
    ¬ screeningPos p < Real.log 2 :=
  not_lt.mpr (screeningPos_ge_onset hp)

/-- Euler screening coefficient at label `κ`: `p^{-κ}` as
`exp(-κ log p)`. -/
def eulerCoeff (p : ℕ) (κ : ℂ) : ℂ :=
  Complex.exp (-κ * (Real.log p : ℂ))

/-- On the fixed line the coefficient modulus is `p^{-1/2}`,
independent of the ordinate `τ`. -/
theorem eulerCoeff_kappa_abs {p : ℕ} (_hp : 0 < p) (τ : ℝ) :
    ‖eulerCoeff p (kappa τ)‖ =
      Real.exp (-(Real.log p) / 2) := by
  unfold eulerCoeff kappa
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im]
  norm_num
  ring

/-- At `p = 2`, `τ = 0`: coefficient is `exp(-(log 2)/2) = 1/√2`
in modulus, the first screening strength. -/
theorem eulerCoeff_two_zero_abs :
    ‖eulerCoeff 2 (kappa 0)‖ =
      Real.exp (-(Real.log 2) / 2) :=
  eulerCoeff_kappa_abs (by norm_num) 0

/-- Shadow pair coefficients are conjugate on the fixed line:
screening sees the fold pair as conjugates. -/
theorem eulerCoeff_shadow_conj (p : ℕ) (τ : ℝ) :
    eulerCoeff p (kappa (-τ)) =
      starRingEnd ℂ (eulerCoeff p (kappa τ)) := by
  unfold eulerCoeff kappa
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im] <;> norm_num <;> ring

end GppPrimeScreeningOnset

end

#print axioms GppPrimeScreeningOnset.eulerCoeff_kappa_abs
#print axioms GppPrimeScreeningOnset.screeningPos_ge_onset
#print axioms GppPrimeScreeningOnset.eulerCoeff_shadow_conj
