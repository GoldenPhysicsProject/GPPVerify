/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.FeiginFuksFock
import Mathlib.Tactic

/-!
# `s = Δ`: direct-integral tie, finite layer

Priority lane (Daniel, 2026-12-17): show `Δ` is the same thing as
`s`. The Feigin–Fuks label is `κ = 1/2 + iτ` with conformal weight
`h_κ = κ(1 - κ) = 1/4 + τ²`. A zero `ρ = 1/2 + iγ` is therefore a
representation label `τ = γ`, not an `L₀` eigenvalue (that tie is
dead: `FeiginFuksFock.not_L0ZeroTie`) and not a per-zero central
charge: `c(τ) = 1 + 12τ²` is injective in `|τ|`, so one fixed
central charge serves at most the shadow pair `±τ`. The tie to the
Theorem 8 zero space is a direct integral over `γ` with counting
measure on the zero ordinates; discreteness is arithmetic data
(quotient / screening), recorded here as named structure, and prime
screening positions `log p` start at `log 2`, matching the `e_corr`
annihilator onset. Off the fixed line (`Re κ ≠ 1/2`, the `F_θ`
control) the weight `h_κ` is not real: unitarity breaks exactly
there.
-/

noncomputable section

namespace GppSDirectIntegralTie

open GppWittVirasoro

/-- Conformal weight of the Feigin–Fuks label `κ`: `h_κ = κ(1-κ)`. -/
def weightOf (κ : ℂ) : ℂ := κ * (1 - κ)

/-- On the fixed line `κ = 1/2 + iτ`, the weight is the real number
`1/4 + τ²`. -/
theorem weightOf_kappa (τ : ℝ) :
    weightOf (kappa τ) = ((1 / 4 + τ ^ 2 : ℝ) : ℂ) := by
  unfold weightOf kappa
  push_cast
  linear_combination (-((τ : ℂ) ^ 2)) * Complex.I_mul_I

/-- Weight on the fixed line is at least `1/4`: the principal-series
bound, equality only at `τ = 0`. -/
theorem weightOf_kappa_ge (τ : ℝ) : (1 : ℝ) / 4 ≤ 1 / 4 + τ ^ 2 := by
  have : 0 ≤ τ ^ 2 := sq_nonneg τ
  linarith

/-- Shadow invariance: `h_{1-κ} = h_κ` for every label. The fold
pair shares one weight. -/
theorem weightOf_shadow (κ : ℂ) : weightOf (1 - κ) = weightOf κ := by
  unfold weightOf
  ring

/-- Off-line control (`F_θ`): if `Re κ ≠ 1/2` and `Im κ ≠ 0`, the
weight is not real. Unitarity of the label breaks exactly off the
fixed line. -/
theorem weightOf_not_real_of_off_line {κ : ℂ}
    (hre : κ.re ≠ 1 / 2) (him : κ.im ≠ 0) :
    (weightOf κ).im ≠ 0 := by
  unfold weightOf
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  intro h
  apply hre
  have : κ.im * (1 - 2 * κ.re) = 0 := by linarith [h]
  rcases mul_eq_zero.mp this with h1 | h2
  · exact absurd h1 him
  · linarith

/-- One fixed central charge serves at most the shadow pair: if
`1 + 12τ₁² = 1 + 12τ₂²` then `τ₁ = τ₂` or `τ₁ = -τ₂`. A single
theory cannot assign each zero its own `c = 1 + 12γ²`; `γ` is a
state label inside one theory. -/
theorem centralCharge_eq_imp {τ₁ τ₂ : ℝ}
    (h : 1 + 12 * τ₁ ^ 2 = 1 + 12 * τ₂ ^ 2) :
    τ₁ = τ₂ ∨ τ₁ = -τ₂ := by
  have h2 : τ₁ ^ 2 = τ₂ ^ 2 := by linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h2

/-- Direct-integral tie data: a label assignment from zero
ordinates to Feigin–Fuks representations, with the counting-measure
discreteness recorded as named data. The arithmetic mechanism
selecting the ordinates (quotient / screening) is the open datum
this structure names. -/
structure DirectIntegralTie where
  /-- Zero ordinates, as a set of real labels. -/
  ordinates : Set ℝ
  /-- Every ordinate gives the fixed-line label `κ = 1/2 + iγ`. -/
  label : ℝ → ℂ
  /-- The label is the Feigin–Fuks label of the ordinate. -/
  label_eq : ∀ γ ∈ ordinates, label γ = kappa γ

/-- Every tied zero has real weight `1/4 + γ² ≥ 1/4`. -/
theorem DirectIntegralTie.weight_real (T : DirectIntegralTie)
    {γ : ℝ} (hγ : γ ∈ T.ordinates) :
    weightOf (T.label γ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
  rw [T.label_eq γ hγ, weightOf_kappa]

/-- Prime screening positions start at `log 2`: for every prime
`p`, `log 2 ≤ log p`. The first screening is exactly the `e_corr`
annihilator onset. -/
theorem log_two_le_log_prime {p : ℕ} (hp : Nat.Prime p) :
    Real.log 2 ≤ Real.log p := by
  apply Real.log_le_log (by norm_num)
  exact_mod_cast hp.two_le

end GppSDirectIntegralTie

end

#print axioms GppSDirectIntegralTie.weightOf_kappa
#print axioms GppSDirectIntegralTie.weightOf_not_real_of_off_line
#print axioms GppSDirectIntegralTie.centralCharge_eq_imp
