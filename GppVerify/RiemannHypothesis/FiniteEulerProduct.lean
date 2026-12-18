/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.EulerFactorFinite
import Mathlib.Tactic

/-!
# Finite Euler product over prime sets

`s = Δ` regardless; mechanism layer. Over a finite set of
primes the defect partition function is the product of Euler
factors. Its modulus on the equator is the product of
`p^{-1/2}` over the set, independent of the ordinate: prime
defects move phases on the unit circle, moduli are fixed by
the equator. Off the equator every factor's modulus moves —
the `F_θ` control.
-/

noncomputable section

namespace GppFiniteEulerProduct

open GppEulerFactorFinite GppWittVirasoro

/-- Finite Euler product of single-winding amplitudes. -/
def finiteEuler (S : Finset ℕ) (κ : ℂ) : ℂ :=
  ∏ p ∈ S, windingAmp p 1 κ

/-- Empty product is one: no defects, no partition function. -/
theorem finiteEuler_empty (κ : ℂ) :
    finiteEuler ∅ κ = 1 := by
  simp [finiteEuler]

/-- Inserting a prime multiplies by its winding amplitude:
defects compose multiplicatively. -/
theorem finiteEuler_insert {S : Finset ℕ} {p : ℕ}
    (hp : p ∉ S) (κ : ℂ) :
    finiteEuler (insert p S) κ =
      windingAmp p 1 κ * finiteEuler S κ := by
  simp [finiteEuler, Finset.prod_insert hp]

/-- Equator modulus of the finite product: product of
`exp(-log p / 2)`, ordinate-independent. -/
theorem finiteEuler_modulus_equator (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p) (γ : ℝ) :
    ‖finiteEuler S (kappa γ)‖ =
      ∏ p ∈ S, Real.exp (-(Real.log p) / 2) := by
  unfold finiteEuler
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro p hp
  unfold windingAmp
  simp only [Nat.cast_one, neg_mul, one_mul]
  convert GppJointEigenfunction.powerSeq_eigen_modulus_equator
    (p := p) (hS p hp) γ using 2
  ring

end GppFiniteEulerProduct

end

#print axioms GppFiniteEulerProduct.finiteEuler_modulus_equator
