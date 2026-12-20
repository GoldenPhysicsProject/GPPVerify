/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ConcreteOperatorFinite
import Mathlib.Tactic

/-!
# Zero orbital, finite layer

`s = Δ` regardless; mechanism layer. D as sum of zero
orbitals, no zeros as input in construction, spectrum read
off. Finite form: orbital weight positive, finite sum
positive, shadow pair equal weight.
-/

noncomputable section

namespace GppZeroOrbitalFinite

/-- Orbital weight at ordinate. -/
def orbitalWeight (γ : ℝ) : ℝ :=
  1 / (1 / 4 + γ ^ 2)

theorem orbitalWeight_pos (γ : ℝ) :
    0 < orbitalWeight γ := by
  unfold orbitalWeight
  positivity

theorem orbitalWeight_neg (γ : ℝ) :
    orbitalWeight (-γ) = orbitalWeight γ := by
  simp [orbitalWeight]

open Finset in
theorem orbital_sum_pos {S : Finset ℝ} (hS : S.Nonempty) :
    0 < ∑ γ ∈ S, orbitalWeight γ := by
  apply Finset.sum_pos
  · intro γ _
    exact orbitalWeight_pos γ
  · exact hS

end GppZeroOrbitalFinite

end

#print axioms GppZeroOrbitalFinite.orbital_sum_pos
