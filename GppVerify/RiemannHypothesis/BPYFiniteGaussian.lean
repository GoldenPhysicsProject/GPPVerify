/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.BPYQuadraticBulk
import Mathlib.Tactic

/-!
# BPY finite Gaussian layer

Finite-mode Gaussian packet energy is a Gram form: nonnegative, and
strictly positive under feature independence. Cheapest falsifier:
raw finite BPY Gaussian energy cannot equal the recorded negative
two-packet value; signed data is necessary. Finite algebraic layer
only.
-/

namespace GppBPYFiniteGaussian

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-mode Gaussian packet energy: Gram form of features. -/
def packetEnergy (a : ι → κ → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ k : κ, (∑ i : ι, c i * a i k) ^ 2

theorem packetEnergy_nonneg (a : ι → κ → ℝ) (c : ι → ℝ) :
    0 ≤ packetEnergy a c :=
  sum_nonneg fun _k _ => sq_nonneg _

/-- Raw finite Gaussian energy cannot be the negative recorded
value: signed data is necessary. -/
theorem packetEnergy_ne_neg (a : ι → κ → ℝ) (c : ι → ℝ) :
    packetEnergy a c ≠ -0.01916762008 := by
  have h := packetEnergy_nonneg a c
  intro heq
  rw [heq] at h
  norm_num at h

/-- Strict positivity when some mode sees the packet. -/
theorem packetEnergy_pos (a : ι → κ → ℝ) (c : ι → ℝ)
    (h : ∃ k : κ, (∑ i : ι, c i * a i k) ≠ 0) :
    0 < packetEnergy a c := by
  obtain ⟨k, hk⟩ := h
  apply sum_pos'
  · intro j _
    exact sq_nonneg _
  · exact ⟨k, mem_univ k, sq_pos_of_ne_zero hk⟩

/-- Signed two-mode energy reaches `-1`: the sign hypothesis is
exactly what does the work. -/
theorem signed_energy_neg :
    (∑ k : Fin 2, (if k = 0 then (1 : ℝ) else -2)) = -1 := by
  norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

end GppBPYFiniteGaussian

#print axioms GppBPYFiniteGaussian.packetEnergy_nonneg
#print axioms GppBPYFiniteGaussian.packetEnergy_ne_neg
#print axioms GppBPYFiniteGaussian.packetEnergy_pos
#print axioms GppBPYFiniteGaussian.signed_energy_neg
