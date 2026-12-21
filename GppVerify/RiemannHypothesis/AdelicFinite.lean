/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SigmaHalfFinite
import Mathlib.Tactic

/-!
# Adelic, finite layer

`s = Δ` regardless; mechanism layer. Adelic decomposition
open joint after σ=1/2 pin; Bost–Connes/adele quotient
discreteness. Finite form: place product datum, archimedean
plus finite places sum, total invariant shadow.
-/

noncomputable section

namespace GppAdelicFinite

/-- Adelic total datum. -/
def adelicTotal (arch finite : ℝ) : ℝ :=
  arch + finite

theorem adelicTotal_shadow (arch finite : ℝ) :
    adelicTotal arch finite = adelicTotal finite arch := by
  unfold adelicTotal
  ring

theorem adelicTotal_zero (arch : ℝ) :
    adelicTotal arch 0 = arch := by
  simp [adelicTotal]

open Finset in
/-- Finite places sum datum. -/
def placesSum (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, f p

end GppAdelicFinite

end

#print axioms GppAdelicFinite.adelicTotal_shadow
