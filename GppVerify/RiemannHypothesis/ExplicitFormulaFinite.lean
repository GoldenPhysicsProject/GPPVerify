/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ScatteringPhase
import Mathlib.Tactic

/-!
# Explicit formula, finite layer

`s = Δ` regardless; mechanism layer. The explicit formula
pairs prime sums against zero sums through a test function.
Finite form: a test weight `h` evaluated at screening
positions `log p`, summed over a prime set, against the same
weight at zero ordinates. Duality is the statement that the
two sums agree up to archimedean terms; here the finite
pairing structure and its linearity are exact.
-/

noncomputable section

namespace GppExplicitFormulaFinite

/-- Prime-side pairing: test weight at screening positions. -/
def primeSide (S : Finset ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑ p ∈ S, h (Real.log p)

/-- Zero-side pairing: test weight at ordinates. -/
def zeroSide (Z : Finset ℝ) (h : ℝ → ℂ) : ℂ :=
  ∑ γ ∈ Z, h γ

theorem primeSide_empty (h : ℝ → ℂ) :
    primeSide ∅ h = 0 := by
  simp [primeSide]

theorem zeroSide_empty (h : ℝ → ℂ) :
    zeroSide ∅ h = 0 := by
  simp [zeroSide]

/-- Pairing is linear in the test weight, prime side. -/
theorem primeSide_add (S : Finset ℕ) (h g : ℝ → ℂ) :
    primeSide S (fun x => h x + g x) =
      primeSide S h + primeSide S g := by
  simp [primeSide, Finset.sum_add_distrib]

/-- Pairing is linear in the test weight, zero side. -/
theorem zeroSide_add (Z : Finset ℝ) (h g : ℝ → ℂ) :
    zeroSide Z (fun x => h x + g x) =
      zeroSide Z h + zeroSide Z g := by
  simp [zeroSide, Finset.sum_add_distrib]

/-- Duality datum: prime side equals zero side plus
archimedean correction, recorded as exact structure. The
archimedean term is named data, derived in the full theory
from the gamma factor. -/
structure ExplicitDuality (S : Finset ℕ) (Z : Finset ℝ)
    (h : ℝ → ℂ) where
  archTerm : ℂ
  duality : primeSide S h = zeroSide Z h + archTerm

end GppExplicitFormulaFinite

end

#print axioms GppExplicitFormulaFinite.primeSide_add
