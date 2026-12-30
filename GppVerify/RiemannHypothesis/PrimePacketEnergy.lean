/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimeCoeffShell
import Mathlib.Tactic

/-!
# Prime packet energy

Literal scope: finite packet `S : Finset ℝ`, energy
`∑ p in S, coeff p ^ 2`.
-/

open Real Finset

namespace GppPrimePacket

/-- Packet energy. -/
noncomputable def energy (S : Finset ℝ) : ℝ :=
  ∑ p ∈ S, GppPrimeCoeff.coeff p ^ 2

theorem energy_nonneg (S : Finset ℝ) : 0 ≤ energy S :=
  sum_nonneg fun _p _ => sq_nonneg _

theorem energy_empty : energy ∅ = 0 := by simp [energy]

theorem energy_singleton (p : ℝ) :
    energy {p} = GppPrimeCoeff.coeff p ^ 2 := by simp [energy]

/-- Energy in shell coefficients. -/
theorem energy_eq (S : Finset ℝ) (hS : ∀ p ∈ S, 1 < p) :
    energy S = ∑ p ∈ S, (log p) ^ 2 / p :=
  sum_congr rfl fun p hp => GppPrimeCoeff.coeff_sq (hS p hp)

/-- Scaling: scaled coefficients scale energy by `c ^ 2`. -/
theorem energy_scaling (S : Finset ℝ) (c : ℝ) :
    (∑ p ∈ S, (c * GppPrimeCoeff.coeff p) ^ 2) = c ^ 2 * energy S := by
  rw [energy, mul_sum]
  exact sum_congr rfl fun _p _ => by ring

end GppPrimePacket

#print axioms GppPrimePacket.energy_nonneg
#print axioms GppPrimePacket.energy_eq
#print axioms GppPrimePacket.energy_scaling
