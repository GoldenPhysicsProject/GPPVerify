/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.CentreSlopeConjectureFinite
import Mathlib.Tactic

/-!
# Complex return conjecture, finite layer

Touchstone bolder, BamBam reply, Daniel 2026-12-24:
complex sigma return exp((1-2 sigma) L) = 1, L nonzero
real, forces Re sigma = 1/2 by modulus alone, phase
alignment redundant. Failure log: phase alone does not
force centre, sigma real off centre phase zero modulus
not one. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppComplexReturnConjectureFinite

theorem complex_return_centre {σ : ℂ} {L : ℝ} (hL : L ≠ 0)
    (h : Complex.exp ((1 - 2 * σ) * L) = 1) :
    σ.re = 1 / 2 := by
  have hnorm : ‖Complex.exp ((1 - 2 * σ) * L)‖ = 1 := by
    rw [h]
    simp
  rw [Complex.norm_exp] at hnorm
  have hre : ((1 - 2 * σ) * L).re = 0 := by
    have h1 : Real.exp (((1 - 2 * σ) * L).re) = Real.exp 0 := by
      rw [Real.exp_zero]; exact hnorm
    exact Real.exp_injective h1
  simp at hre
  rcases hre with h1 | h1
  · linarith [h1]
  · exact absurd h1 hL

theorem phase_alone_not_centre :
    ∃ σ : ℂ, σ.re ≠ 1 / 2 ∧
      (Complex.exp ((1 - 2 * σ) * 1)).im = 0 := by
  refine ⟨0, by simp, ?_⟩
  have hexp : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; norm_num
  have harg : (1 - 2 * (0 : ℂ)) * 1 = 1 := by norm_num
  rw [harg, hexp]
  exact Complex.ofReal_im _

end GppComplexReturnConjectureFinite

end

#print axioms GppComplexReturnConjectureFinite.complex_return_centre
