/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BalanceIff
import GppVerify.RiemannHypothesis.PacketUnion
import Mathlib.Tactic

/-!
# Coverage monotone

Literal scope: finite packets, explicit `f`.
-/

namespace GppCoverageMono

open GppArithmeticReflection GppWeilLadder

/-- Coverage improves with packet. -/
theorem covered_mono {S T : Finset ℝ} (f : ℝ → ℝ)
    (hST : S ⊆ T)
    (h : primeSide (autocorr f) ≤
      (∑ p ∈ S, GppWavePacket.Ψ S p ^ 2) +
        poleTerm (autocorr f)) :
    primeSide (autocorr f) ≤
      (∑ p ∈ T, GppWavePacket.Ψ T p ^ 2) +
        poleTerm (autocorr f) := by
  rw [GppWavePacket.norm_sq_eq_energy] at h ⊢
  have := GppPacketUnion.energy_mono hST
  linarith

end GppCoverageMono

#print axioms GppCoverageMono.covered_mono
