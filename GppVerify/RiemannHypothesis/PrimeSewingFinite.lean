/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.UnitaryEquatorFinite
import Mathlib.Tactic

/-!
# Prime sewing, finite layer

`s = Δ` regardless; mechanism layer. How primes make
zeroes on unit circle, prime-sewn construction. Finite
form: prime phase total, sewing sum.
-/

noncomputable section

namespace GppPrimeSewingFinite

open Finset in
/-- Prime sewing total datum. -/
def sewingTotal (S : Finset ℝ) (phase : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S, phase p

open Finset in
theorem sewingTotal_empty (phase : ℝ → ℝ) :
    sewingTotal ∅ phase = 0 := by
  simp [sewingTotal]

end GppPrimeSewingFinite

end

#print axioms GppPrimeSewingFinite.sewingTotal_empty
