/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PrimePacketEnergy
import Mathlib.Tactic

/-!
# Scalar debt balance

Literal scope: `debt s E = s - E` for reals `s E`, and packet
energy instance.
-/

namespace GppScalarDebt

/-- Scalar debt. -/
def debt (s E : ℝ) : ℝ := s - E

theorem debt_eq_zero_iff {s E : ℝ} : debt s E = 0 ↔ s = E := by
  unfold debt
  exact sub_eq_zero

theorem debt_nonneg_iff {s E : ℝ} : 0 ≤ debt s E ↔ E ≤ s := by
  unfold debt
  exact sub_nonneg

theorem debt_neg {s E : ℝ} : debt E s = -debt s E := by
  unfold debt
  ring

/-- Packet debt nonneg exactly when scalar covers energy. -/
theorem packet_debt_nonneg_iff (S : Finset ℝ) (s : ℝ) :
    0 ≤ debt s (GppPrimePacket.energy S) ↔
      GppPrimePacket.energy S ≤ s :=
  debt_nonneg_iff

/-- Scaling falsifier: scaled energy keeps zero debt only at
unit scale or zero energy. -/
theorem scaling_balance {s E c : ℝ} (h : debt s E = 0)
    (h' : debt s (c ^ 2 * E) = 0) : c ^ 2 = 1 ∨ E = 0 := by
  rw [debt_eq_zero_iff] at h h'
  by_cases hE : E = 0
  · exact Or.inr hE
  · left
    have : c ^ 2 * E = E := by rw [← h', h]
    have := (mul_eq_right₀ hE).mp this
    exact this

end GppScalarDebt

#print axioms GppScalarDebt.debt_eq_zero_iff
#print axioms GppScalarDebt.packet_debt_nonneg_iff
#print axioms GppScalarDebt.scaling_balance
