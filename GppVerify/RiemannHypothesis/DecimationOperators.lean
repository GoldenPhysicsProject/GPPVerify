/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeDefectEigen
import Mathlib.Tactic

/-!
# Decimation operators, concrete

`s = Δ` dialog Round 7. The prime defect at the coefficient
layer is the decimation operator `(D_p a)(n) = a(pn)`: a
non-invertible correspondence, not a symmetry of the circle.
Composition is multiplication of indices, decimations commute,
and eigen is exactly `D_p a = α • a`. The Hecke fusion data
lives in how these operators compose with the dual averaging
operator; this module is the concrete decimation layer.
-/

noncomputable section

namespace GppDecimationOperators

open GppPrimeDefectEigen

/-- Decimation operator at index `p` on coefficient sequences. -/
def decimate (p : ℕ) (a : ℕ → ℂ) : ℕ → ℂ := fun n => a (p * n)

theorem decimate_apply (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    decimate p a n = a (p * n) := rfl

/-- Composition of decimations is decimation at the product. -/
theorem decimate_comp (p q : ℕ) (a : ℕ → ℂ) :
    decimate p (decimate q a) = decimate (p * q) a := by
  funext n
  simp only [decimate]
  congr 1
  ring

/-- Decimations commute: the finite Hecke shadow. -/
theorem decimate_comm (p q : ℕ) (a : ℕ → ℂ) :
    decimate p (decimate q a) = decimate q (decimate p a) := by
  rw [decimate_comp, decimate_comp, mul_comm]

/-- Decimation at `1` is the identity. -/
theorem decimate_one (a : ℕ → ℂ) : decimate 1 a = a := by
  funext n
  simp [decimate]

/-- Eigen is exactly the eigenvector equation for `D_p`. -/
theorem decimationEigen_iff {a : ℕ → ℂ} {p : ℕ} {α : ℂ} :
    DecimationEigen a p α ↔ decimate p a = fun n => α * a n := by
  constructor
  · intro h
    funext n
    exact h n
  · intro h n
    have := congrFun h n
    exact this

/-- Decimation is linear in the coefficients. -/
theorem decimate_add (p : ℕ) (a b : ℕ → ℂ) :
    decimate p (fun n => a n + b n) =
      fun n => decimate p a n + decimate p b n := rfl

theorem decimate_smul (p : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    decimate p (fun n => c * a n) =
      fun n => c * decimate p a n := rfl

/-- Decimation at `p ≥ 2` is not invertible on coefficient
sequences: it kills the spectator supported at `1`. -/
theorem decimate_not_injective {p : ℕ} (hp : 2 ≤ p) :
    ¬ Function.Injective (decimate p) := by
  intro hinj
  have h : decimate p (fun n => if n = 1 then (1 : ℂ) else 0) =
      decimate p 0 := by
    funext n
    simp [decimate]
    intro hn
    omega
  have := hinj h
  have h1 := congrFun this 1
  simp at h1

end GppDecimationOperators

end

#print axioms GppDecimationOperators.decimate_comp
#print axioms GppDecimationOperators.decimate_not_injective
