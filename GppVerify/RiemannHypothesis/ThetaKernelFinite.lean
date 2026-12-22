/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BeurlingFinite
import Mathlib.Tactic

/-!
# Theta kernel, finite layer

`s = Δ` regardless; mechanism layer. #876 theta-kernel
Euler sieve landed main. Finite form: kernel weight
positive, shadow equal, sieve sum positive.
-/

noncomputable section

namespace GppThetaKernelFinite

/-- Kernel weight datum. -/
def kernelWeight (γ : ℝ) : ℝ :=
  1 / (1 + γ ^ 2)

theorem kernelWeight_pos (γ : ℝ) :
    0 < kernelWeight γ := by
  unfold kernelWeight
  positivity

theorem kernelWeight_shadow (γ : ℝ) :
    kernelWeight (-γ) = kernelWeight γ := by
  simp [kernelWeight]

open Finset in
theorem kernel_sum_pos {S : Finset ℝ} (hS : S.Nonempty) :
    0 < ∑ γ ∈ S, kernelWeight γ := by
  apply Finset.sum_pos
  · intro γ _
    exact kernelWeight_pos γ
  · exact hS

end GppThetaKernelFinite

end

#print axioms GppThetaKernelFinite.kernel_sum_pos
