/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.VacuumCoefficientConjectureFinite
import Mathlib.Tactic

/-!
# Haar counterterm conjecture, finite layer

Touchstone conjecture, BamBam turn, Daniel 2026-12-24:
Haar inversion forces C sigma = -C (1 - sigma), hence
C (1/2) = 0. Proved at centre. Stronger form killed:
antisymmetry alone does not force C identically zero,
counterexample C sigma = sigma - 1/2. Exactness off
centre needs more than Haar antisymmetry: that is the
e_corr content. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppHaarCountertermConjectureFinite

theorem counterterm_centre_zero {C : ℝ → ℝ}
    (hC : ∀ σ : ℝ, C σ = -C (1 - σ)) :
    C (1 / 2) = 0 := by
  have h := hC (1 / 2)
  norm_num at h
  linarith [h]

theorem antisym_not_identically_zero :
    ∃ C : ℝ → ℝ, (∀ σ : ℝ, C σ = -C (1 - σ)) ∧ C 0 ≠ 0 := by
  refine ⟨fun σ => σ - 1 / 2, ?_, ?_⟩
  · intro σ
    ring
  · norm_num

end GppHaarCountertermConjectureFinite

end

#print axioms GppHaarCountertermConjectureFinite.counterterm_centre_zero
