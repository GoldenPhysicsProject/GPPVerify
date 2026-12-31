/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimePacketEnergy
import Mathlib.Tactic

/-!
# Finite wavefunction packet

Literal scope: `Ψ S p = if p ∈ S then coeff p else 0`.
-/

open Finset

namespace GppWavePacket

/-- Finite packet wavefunction. -/
noncomputable def Ψ (S : Finset ℝ) (p : ℝ) : ℝ :=
  if p ∈ S then GppPrimeCoeff.coeff p else 0

theorem Ψ_of_mem {S : Finset ℝ} {p : ℝ} (hp : p ∈ S) :
    Ψ S p = GppPrimeCoeff.coeff p := if_pos hp

theorem Ψ_of_not_mem {S : Finset ℝ} {p : ℝ} (hp : p ∉ S) :
    Ψ S p = 0 := if_neg hp

/-- Squared norm over packet is energy. -/
theorem norm_sq_eq_energy (S : Finset ℝ) :
    (∑ p ∈ S, Ψ S p ^ 2) = GppPrimePacket.energy S := by
  unfold GppPrimePacket.energy
  exact sum_congr rfl fun p hp => by rw [Ψ_of_mem hp]

theorem norm_sq_nonneg (S : Finset ℝ) :
    0 ≤ ∑ p ∈ S, Ψ S p ^ 2 := by
  rw [norm_sq_eq_energy]
  exact GppPrimePacket.energy_nonneg S

end GppWavePacket

#print axioms GppWavePacket.norm_sq_eq_energy
#print axioms GppWavePacket.norm_sq_nonneg
