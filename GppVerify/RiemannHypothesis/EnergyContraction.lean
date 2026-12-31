/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.L2Norm
import Mathlib.Tactic

/-!
# Energy contraction: finite tail difference bound

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. In finite energy, the tail difference splits exactly
into two bilinear pieces (`finite_tail_diff`), each controlled by
Cauchy--Schwarz, giving a squared difference bound
(`finite_tail_diff_sq_le`): twice the sum of two products, difference
energy times lag energy and base energy times difference lag energy,
heuristic Lipschitz reading. Finite scope only. A contraction
conclusion for prime targets would follow if those energy products
were small uniformly in the lag, heuristic reading; whether prime
targets admit that is the named obligation. The shifted
control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppEnergyContraction

open GppL2Norm

/-- Finite tail difference splits into two bilinear pieces. -/
theorem finite_tail_diff (a b : ℕ → ℝ) (q N : ℕ) :
    (∑ k ∈ Finset.range N, a (k + 2) * a (q * (k + 2)))
      - ∑ k ∈ Finset.range N, b (k + 2) * b (q * (k + 2))
    = (∑ k ∈ Finset.range N, (a (k + 2) - b (k + 2)) * a (q * (k + 2)))
      + ∑ k ∈ Finset.range N, b (k + 2) * (a (q * (k + 2)) - b (q * (k + 2))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Squared finite tail difference bounded by energies. -/
theorem finite_tail_diff_sq_le (a b : ℕ → ℝ) (q N : ℕ) :
    ((∑ k ∈ Finset.range N, a (k + 2) * a (q * (k + 2)))
      - ∑ k ∈ Finset.range N, b (k + 2) * b (q * (k + 2))) ^ 2
    ≤ 2 * (finiteEnergy (fun n => a n - b n) N * finiteLagEnergy a q N
      + finiteEnergy b N * finiteLagEnergy (fun n => a n - b n) q N) := by
  rw [finite_tail_diff]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun k => a (k + 2) - b (k + 2)) (fun k => a (q * (k + 2)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun k => b (k + 2)) (fun k => a (q * (k + 2)) - b (q * (k + 2)))
  have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    intro x y
    nlinarith [sq_nonneg (x - y)]
  calc ((∑ k ∈ Finset.range N, (a (k + 2) - b (k + 2)) * a (q * (k + 2)))
        + ∑ k ∈ Finset.range N,
          b (k + 2) * (a (q * (k + 2)) - b (q * (k + 2)))) ^ 2
      ≤ 2 * ((∑ k ∈ Finset.range N,
            (a (k + 2) - b (k + 2)) * a (q * (k + 2))) ^ 2
          + (∑ k ∈ Finset.range N,
            b (k + 2) * (a (q * (k + 2)) - b (q * (k + 2)))) ^ 2) := hsq _ _
    _ ≤ 2 * (finiteEnergy (fun n => a n - b n) N * finiteLagEnergy a q N
          + finiteEnergy b N
            * finiteLagEnergy (fun n => a n - b n) q N) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add h1 h2

end GppEnergyContraction

end

#print axioms GppEnergyContraction.finite_tail_diff
#print axioms GppEnergyContraction.finite_tail_diff_sq_le
