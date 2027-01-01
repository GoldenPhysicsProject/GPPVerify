/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PsiInversion
import Mathlib.Tactic

/-!
# Shifted leak

Literal scope: one packet term, positive shift.
-/

namespace GppShiftedLeak

/-- Shifted term loses positive energy. -/
theorem leak_pos {S : Finset ℝ} {p θ : ℝ}
    (hpS : p ∈ S) (hp : 1 < p) (hθ : 0 < θ) :
    0 < GppWavePacket.Ψ S p ^ 2 -
      (Real.exp (-θ) * GppWavePacket.Ψ S p) ^ 2 := by
  have hpsi : 0 < GppWavePacket.Ψ S p := by
    rw [GppWavePacket.Ψ_of_mem hpS]
    exact GppPrimeCoeff.coeff_pos hp
  have hexp : Real.exp (-θ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hpos := Real.exp_pos (-θ)
  have h1 : Real.exp (-θ) * GppWavePacket.Ψ S p <
      GppWavePacket.Ψ S p := by
    have := mul_lt_mul_of_pos_right hexp hpsi
    simpa using this
  have h2 : 0 < Real.exp (-θ) * GppWavePacket.Ψ S p :=
    mul_pos hpos hpsi
  have hfactor :
      GppWavePacket.Ψ S p ^ 2 -
          (Real.exp (-θ) * GppWavePacket.Ψ S p) ^ 2 =
        (GppWavePacket.Ψ S p -
          Real.exp (-θ) * GppWavePacket.Ψ S p) *
        (GppWavePacket.Ψ S p +
          Real.exp (-θ) * GppWavePacket.Ψ S p) := by ring
  rw [hfactor]
  exact mul_pos (by linarith) (by linarith)

end GppShiftedLeak

#print axioms GppShiftedLeak.leak_pos
