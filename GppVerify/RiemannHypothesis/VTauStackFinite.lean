/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.AlphaOneStackFinite
import Mathlib.Tactic

/-!
# V tau stack, finite layer

`s = Δ` regardless; mechanism layer. U_τ gauge closed
two-sided, untwisted lock. Finite form: translation
datum group laws.
-/

noncomputable section

namespace GppVTauStackFinite

/-- Translation datum. -/
def vTau (τ x : ℝ) : ℝ :=
  x + τ

theorem vTau_zero (x : ℝ) :
    vTau 0 x = x := by
  simp [vTau]

theorem vTau_comp (τ σ x : ℝ) :
    vTau τ (vTau σ x) = vTau (τ + σ) x := by
  unfold vTau
  ring

theorem vTau_eq_self_iff {τ x : ℝ} :
    vTau τ x = x ↔ τ = 0 := by
  unfold vTau
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    simp

end GppVTauStackFinite

end

#print axioms GppVTauStackFinite.vTau_comp
