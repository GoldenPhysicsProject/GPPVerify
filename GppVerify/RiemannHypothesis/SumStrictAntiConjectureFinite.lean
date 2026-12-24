/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BoundedAdditiveConjectureFinite
import Mathlib.Tactic

/-!
# Sum strict anti conjecture, finite layer

Touchstone turn, BamBam reply, Daniel 2026-12-24:
finite nonempty sum of StrictAnti prime terms is
StrictAnti, unique centre zero; F-theta shift moves
unique zero exactly theta. Failure log: empty sum is
constant zero, every sigma a zero, nonempty load-bearing
exactly as empty prime set return ratio. `s = Δ` regardless.
-/

noncomputable section

namespace GppSumStrictAntiConjectureFinite

theorem sum_strictAnti {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, StrictAnti (F i)) :
    StrictAnti (fun σ => ∑ i ∈ s, F i σ) := by
  intro a b hab
  exact Finset.sum_lt_sum_of_nonempty hs (fun i hi => hF i hi hab)

theorem shifted_unique_zero {F : ℝ → ℝ} (hF : StrictAnti F)
    (hcentre : F (1 / 2) = 0) (θ σ : ℝ)
    (hσ : F (σ - θ) = 0) :
    σ = 1 / 2 + θ := by
  have h := hF.injective (a₁ := σ - θ) (a₂ := 1 / 2)
  have heq : σ - θ = 1 / 2 := h (by rw [hσ, hcentre])
  linarith [heq]

theorem empty_sum_zero (σ : ℝ) :
    (∑ i ∈ (∅ : Finset ℕ), (fun _ : ℕ => σ) i) = 0 := by
  simp

end GppSumStrictAntiConjectureFinite

end

#print axioms GppSumStrictAntiConjectureFinite.sum_strictAnti
