/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrSewingSelector
import GppVerify.RiemannHypothesis.KineticSymbolUpper
import GppVerify.RiemannHypothesis.WindowCancellation
import Mathlib.Tactic

/-!
# `e_corr` sewing selector: the growth class of `rhoBar`

Second layer after `ECorrSewingSelector` (evenness). It records that `rhoBar` is continuous and
has logarithmic growth:

* `rhoBar_continuous : Continuous rhoBar` (the in-tree `GppWindowCancellation.continuous_rhoBar`);
* `rhoBar_log_growth : ∃ C, ∀ r, |rhoBar r| ≤ C + Real.log (2 + |r|)`.

The growth bound is logarithmic in `|r|`, not the quadratic `ArchEnvelope` envelope and not the
linear `GppEcorrScaling.rhoBar_abs_le`. Its proof goes through the proved identification
`rhoBar t = kineticSymbol t + rhoBar 0` (`GppWindowCancellation.rhoBar_eq_kinetic`) with
`kineticSymbol t = Re ψ(1/4 + it/2) − ψ(1/4)`, the in-tree upper bound `kineticSymbol_upper`
and the nonnegativity `kineticSymbol_nonneg`; evenness (`rhoBar_neg`) reduces `r` to `|r|`.
No zero of `ζ` is used.

Scope. This layer places `rhoBar` in the growth class (even, continuous, logarithmic growth)
that the selector argument uses. It does not by itself select `rhoBar`: the uniqueness step
inside that class is the following piece.
-/

open GppPacketPairing GppWindowCancellation

noncomputable section

namespace GppECorrSewingGrowth

/-- `rhoBar` is continuous (the in-tree `continuous_rhoBar`). -/
theorem rhoBar_continuous : Continuous rhoBar := continuous_rhoBar

/-- `rhoBar` grows at most logarithmically: `|ρ̄(r)| ≤ C + log(2 + |r|)`. -/
theorem rhoBar_log_growth :
    ∃ C : ℝ, ∀ r : ℝ, |rhoBar r| ≤ C + Real.log (2 + |r|) := by
  refine ⟨(8 + Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2) + |rhoBar 0|,
    fun r => ?_⟩
  have hev : rhoBar r = GppKinetic.kineticSymbol |r| + rhoBar 0 := by
    rw [← rhoBar_eq_kinetic |r|]
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, rhoBar_neg]
  have hnn := GppKinetic.kineticSymbol_nonneg (abs_nonneg r)
  have hup := GppKinetic.kineticSymbol_upper |r|
  rw [abs_abs] at hup
  have hlog : Real.log (1 + |r|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by linarith)
  have h0 : |rhoBar 0| ≥ 0 := abs_nonneg _
  rw [hev]
  set k := GppKinetic.kineticSymbol |r| with hk
  calc |k + rhoBar 0| ≤ |k| + |rhoBar 0| := abs_add_le _ _
    _ = k + |rhoBar 0| := by rw [abs_of_nonneg hnn]
    _ ≤ _ := by linarith

end GppECorrSewingGrowth

#print axioms GppECorrSewingGrowth.rhoBar_continuous
#print axioms GppECorrSewingGrowth.rhoBar_log_growth
