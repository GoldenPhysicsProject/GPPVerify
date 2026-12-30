/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.UniformEnergy
import Mathlib.Tactic

/-!
# Total energy bound controls every lag

Finite energy is monotone in the window (`finiteEnergy_mono`), and
a uniform total-energy bound `finiteEnergy a N ≤ E` for every
window gives every lag energy at most `E`
(`finiteLagEnergy_le_of_total`), by the lag-versus-total bound of
the previous module.  Whether prime-target coefficients admit a
small total bound is the named obligation: at primes the
coefficient `log p / sqrt p` contributes `(log p)^2 / p` to the
energy, heuristic reading, so smallness would need cancellation
against the archimedean diagonal rather than termwise decay.  The
shifted control fails prime-lag matching earlier, at the prime
step.
-/

noncomputable section

namespace GppTotalEnergy

open GppL2Norm GppUniformEnergy

/-- Finite energy monotone in window. -/
theorem finiteEnergy_mono (a : ℕ → ℝ) {N M : ℕ} (h : N ≤ M) :
    finiteEnergy a N ≤ finiteEnergy a M := by
  unfold finiteEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset.mpr h
  · intro k _ _
    exact sq_nonneg _

/-- Total bound controls every lag. -/
theorem finiteLagEnergy_le_of_total (a : ℕ → ℝ) {q : ℕ}
    (hq : 1 ≤ q) (N : ℕ) {E : ℝ}
    (hE : ∀ M, finiteEnergy a M ≤ E) :
    finiteLagEnergy a q N ≤ E :=
  le_trans (finiteLagEnergy_le a hq N) (hE _)

end GppTotalEnergy

end

#print axioms GppTotalEnergy.finiteEnergy_mono
#print axioms GppTotalEnergy.finiteLagEnergy_le_of_total
