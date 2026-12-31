/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.EnergyContraction
import Mathlib.Tactic

/-!
# Uniform energy: lag energy bounded by total finite energy

Daniel's proposition (2026-12-29): Haar measure compactifies infinity,
and `Ψ` built from prime data gives the Weil value as a Bohr-mean
square norm. Lag indices are distinct, so finite lag energy is at
most total finite energy over a longer window
(`finiteLagEnergy_le`); uniformity in the lag would follow once
total energy is bounded independently of the window, heuristic
reading. Finite scope only. Whether prime-target coefficients have
small total energy, heuristic reading, is the named obligation; prime
coefficients of size `log p / sqrt p` contribute `(log p)^2 / p` at
primes, so smallness would need cancellation against the archimedean
diagonal. The shifted control fails prime-lag matching earlier.
-/

noncomputable section

namespace GppUniformEnergy

open GppL2Norm

/-- Lag energy at most total energy over longer window. -/
theorem finiteLagEnergy_le (a : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    finiteLagEnergy a q N ≤ finiteEnergy a (q * (N + 2)) := by
  unfold finiteLagEnergy finiteEnergy
  refine Finset.sum_le_sum_of_injOn (fun k => q * (k + 2) - 2) ?he ?ht ?h ?hg
  case he =>
    intro k _ l _ hkl
    dsimp only [] at hkl
    have hk2 : 2 ≤ q * (k + 2) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ q * (k + 2) := Nat.mul_le_mul hq (by omega)
    have hl2 : 2 ≤ q * (l + 2) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ q * (l + 2) := Nat.mul_le_mul hq (by omega)
    have h1 : q * (k + 2) = q * (l + 2) := by omega
    have h2 := Nat.mul_left_cancel (by omega : 0 < q) h1
    omega
  case ht =>
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkN0 : k < N := Finset.mem_range.mp hk
    simp only [Finset.mem_range]
    have hprod : 2 ≤ q * (k + 2) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ q * (k + 2) := Nat.mul_le_mul hq (by omega)
    have hkN : k + 2 ≤ N + 2 := by omega
    have h2 : q * (k + 2) ≤ q * (N + 2) :=
      Nat.mul_le_mul_left q hkN
    omega
  case h =>
    exact fun k _ => by
      have h1 : q * (k + 2) - 2 + 2 = q * (k + 2) := by
        have h2 : 2 ≤ q * (k + 2) := by
          calc 2 = 1 * 2 := by norm_num
            _ ≤ q * (k + 2) := Nat.mul_le_mul hq (by omega)
        omega
      rw [h1]
  case hg =>
    exact fun k _ _ => sq_nonneg _

end GppUniformEnergy

end

#print axioms GppUniformEnergy.finiteLagEnergy_le
