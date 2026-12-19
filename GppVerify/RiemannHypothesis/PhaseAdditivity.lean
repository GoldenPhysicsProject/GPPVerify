/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.FiniteEulerProduct
import Mathlib.Tactic

/-!
# Phase additivity over prime sets

`s = Δ` regardless; mechanism layer. On the equator each prime
defect contributes phase `exp(-iγ log p)` on the unit circle.
Over a finite prime set phases add: the product is
`exp(-iγ ∑_{p∈S} log p)`, still tempered. The ordinate γ is
the common clock; primes contribute incommensurate rotations
`log p`, and the zero spectrum is where the total rotation is
consistent with archimedean sewing.
-/

noncomputable section

namespace GppPhaseAdditivity

open GppPrimeDefectEigen

/-- Equator phase of one prime defect. -/
def primePhase (p : ℕ) (γ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (γ : ℂ)) * (Real.log p : ℂ))

theorem primePhase_tempered (p : ℕ) (γ : ℝ) :
    Tempered (primePhase p γ) :=
  GppJointEigenfunction.phase_tempered p γ

/-- Phases add over prime sets. -/
theorem prod_primePhase (S : Finset ℕ) (γ : ℝ) :
    ∏ p ∈ S, primePhase p γ =
      Complex.exp (-(Complex.I * (γ : ℂ)) *
        ((∑ p ∈ S, Real.log p : ℝ) : ℂ)) := by
  induction S using Finset.induction with
  | empty => simp [primePhase]
  | insert p S hp ih =>
      rw [Finset.prod_insert hp, ih, Finset.sum_insert hp]
      unfold primePhase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- Product of equator phases is tempered: joint spectrum on
the unit circle, finite form. -/
theorem prod_primePhase_tempered (S : Finset ℕ) (γ : ℝ) :
    Tempered (∏ p ∈ S, primePhase p γ) := by
  rw [prod_primePhase]
  unfold Tempered
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

end GppPhaseAdditivity

end

#print axioms GppPhaseAdditivity.prod_primePhase
#print axioms GppPhaseAdditivity.prod_primePhase_tempered
