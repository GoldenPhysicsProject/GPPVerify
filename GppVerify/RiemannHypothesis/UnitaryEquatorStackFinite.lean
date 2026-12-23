/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingJointStackFinite
import Mathlib.Tactic

/-!
# Unitary equator stack, finite layer

`s = Δ` regardless; mechanism layer. Equator weight
at half, shadow. Finite form.
-/

noncomputable section

namespace GppUnitaryEquatorStackFinite

/-- Equator weight datum. -/
def equatorWeight (σ γ : ℝ) : ℝ :=
  σ * (1 - σ) + γ ^ 2

theorem equatorWeight_half (γ : ℝ) :
    equatorWeight (1 / 2) γ = 1 / 4 + γ ^ 2 := by
  unfold equatorWeight
  ring

end GppUnitaryEquatorStackFinite

end

#print axioms GppUnitaryEquatorStackFinite.equatorWeight_half
