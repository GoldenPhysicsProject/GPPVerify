/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PhaseAdditivity
import Mathlib.Tactic

/-!
# Log derivative, finite layer

`s = Δ` regardless; mechanism layer. The logarithmic
derivative of the finite Euler product is the sum over primes
of `log p` times winding amplitudes: each prime defect
contributes its screening position `log p` weighted by its
phase. This is the finite form of `-ζ'/ζ = ∑ Λ(n) n^{-s}`:
prime powers carry `log p`, everything else carries zero.
-/

noncomputable section

namespace GppLogDerivativeFinite

open GppEulerFactorFinite

/-- Von Mangoldt weight, finite form: `log p` at prime powers
recorded through the winding index, zero elsewhere in the
single-prime layer. -/
def mangoldtWeight (p k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.log p

theorem mangoldtWeight_zero (p : ℕ) :
    mangoldtWeight p 0 = 0 := by
  simp [mangoldtWeight]

theorem mangoldtWeight_succ (p k : ℕ) :
    mangoldtWeight p (k + 1) = Real.log p := by
  simp [mangoldtWeight]

/-- Finite log-derivative sum over a prime set: screening
positions weighted by winding amplitudes. -/
def finiteLogDeriv (S : Finset ℕ) (κ : ℂ) : ℂ :=
  ∑ p ∈ S, (Real.log p : ℂ) * windingAmp p 1 κ

theorem finiteLogDeriv_empty (κ : ℂ) :
    finiteLogDeriv ∅ κ = 0 := by
  simp [finiteLogDeriv]

theorem finiteLogDeriv_insert {S : Finset ℕ} {p : ℕ}
    (hp : p ∉ S) (κ : ℂ) :
    finiteLogDeriv (insert p S) κ =
      (Real.log p : ℂ) * windingAmp p 1 κ +
        finiteLogDeriv S κ := by
  simp [finiteLogDeriv, Finset.sum_insert hp]

/-- First screening position is `log 2`: the log-derivative
sum over `{2}` is `log 2` times the prime-2 amplitude. -/
theorem finiteLogDeriv_two (κ : ℂ) :
    finiteLogDeriv {2} κ =
      (Real.log 2 : ℂ) * windingAmp 2 1 κ := by
  simp [finiteLogDeriv]

end GppLogDerivativeFinite

end

#print axioms GppLogDerivativeFinite.finiteLogDeriv_insert
