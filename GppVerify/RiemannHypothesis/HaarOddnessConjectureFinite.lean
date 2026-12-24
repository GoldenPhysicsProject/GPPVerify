/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HaarCountertermConjectureFinite
import Mathlib.Tactic

/-!
# Haar oddness conjecture, finite layer

Touchstone question, BamBam turn, Daniel 2026-12-24:
does Haar inversion imply CPT oddness of counterterm,
or is oddness e_corr itself? Finite answer: inversion
sigma -> 1 - sigma alone does not imply oddness,
counterexample constant C = 1. Oddness holds by
construction for a difference C sigma = D sigma - D (1-sigma).
Identifying counterterm with that difference is the
e_corr identification, not Haar alone. `s = Δ` regardless.
-/

noncomputable section

namespace GppHaarOddnessConjectureFinite

/-- Haar inversion datum. -/
def haarInv (σ : ℝ) : ℝ :=
  1 - σ

theorem haarInv_involutive (σ : ℝ) :
    haarInv (haarInv σ) = σ := by
  simp [haarInv]

theorem inversion_not_oddness :
    ∃ C : ℝ → ℝ, ¬ ∀ σ : ℝ, C σ = -C (haarInv σ) := by
  refine ⟨fun _ => 1, ?_⟩
  intro h
  have h0 : (1 : ℝ) = -1 := h 0
  norm_num at h0

/-- Counterterm as Haar difference datum. -/
def countertermDiff (D : ℝ → ℝ) (σ : ℝ) : ℝ :=
  D σ - D (haarInv σ)

theorem countertermDiff_odd (D : ℝ → ℝ) (σ : ℝ) :
    countertermDiff D σ = -countertermDiff D (haarInv σ) := by
  simp [countertermDiff, haarInv]

end GppHaarOddnessConjectureFinite

end

#print axioms GppHaarOddnessConjectureFinite.countertermDiff_odd
