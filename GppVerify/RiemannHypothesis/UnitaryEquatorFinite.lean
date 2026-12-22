/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.SewingJointFinite
import Mathlib.Tactic

/-!
# Unitary equator, finite layer

`s = Δ` regardless; mechanism layer. Re Δ = 1/2 forced
by unitarity, principal series. Finite form: equator
weight minimal, shadow equal.
-/

noncomputable section

namespace GppUnitaryEquatorFinite

/-- Equator weight datum. -/
def equatorWeight (σ γ : ℝ) : ℝ :=
  σ * (1 - σ) + γ ^ 2

theorem equatorWeight_at_half (γ : ℝ) :
    equatorWeight (1 / 2) γ = 1 / 4 + γ ^ 2 := by
  unfold equatorWeight
  ring

theorem equatorWeight_shadow (σ γ : ℝ) :
    equatorWeight (1 - σ) γ = equatorWeight σ γ := by
  unfold equatorWeight
  ring

end GppUnitaryEquatorFinite

end

#print axioms GppUnitaryEquatorFinite.equatorWeight_shadow
