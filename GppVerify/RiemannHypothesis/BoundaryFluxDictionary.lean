/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.WavePacketFinite
import GppVerify.RiemannHypothesis.ActualBalanceLimit
import Mathlib.Tactic

/-!
# Boundary flux dictionary

Literal scope: packet `Ψ`, pole and prime side of explicit `f`.
-/

namespace GppBoundaryFluxDictionary

open GppArithmeticReflection GppWeilLadder

/-- Balance is packet norm plus pole minus prime side. -/
theorem balance_eq (S : Finset ℝ) (f : ℝ → ℝ) :
    GppHardyBalance.balance (GppPrimePacket.energy S)
      (poleTerm (autocorr f)) (primeSide (autocorr f)) =
    (∑ p ∈ S, GppWavePacket.Ψ S p ^ 2) +
      poleTerm (autocorr f) - primeSide (autocorr f) := by
  unfold GppHardyBalance.balance
  rw [GppWavePacket.norm_sq_eq_energy]

/-- Packet coefficient is shell volume over `sqrt p`. -/
theorem psi_eq_shell {S : Finset ℝ} {p : ℝ}
    (hpS : p ∈ S) (hp : 1 < p) :
    GppWavePacket.Ψ S p =
      (∫ x in (1 : ℝ)..p, x⁻¹) / Real.sqrt p := by
  rw [GppWavePacket.Ψ_of_mem hpS,
    GppPrimeCoeff.coeff_eq_shell hp]

end GppBoundaryFluxDictionary

#print axioms GppBoundaryFluxDictionary.balance_eq
#print axioms GppBoundaryFluxDictionary.psi_eq_shell
