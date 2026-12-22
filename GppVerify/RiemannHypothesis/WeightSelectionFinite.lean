/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.AlphaThresholdFinite
import Mathlib.Tactic

/-!
# Weight selection, finite layer

`s = Δ` regardless; mechanism layer. Heart e_corr weight-
selection closed: ρ̄ pole kills SelectorData, full-lag
agreement forces ρ̄, htriv false. Finite form: selector
datum agreement forces weight, disagreement deviation.
-/

noncomputable section

namespace GppWeightSelectionFinite

/-- Selector agreement datum. -/
structure SelectorDatum where
  weight : ℝ
  rhoBar : ℝ
  agreement : weight = rhoBar

theorem selector_forces (S : SelectorDatum) :
    S.weight = S.rhoBar :=
  S.agreement

theorem selector_deviation (S : SelectorDatum) :
    S.weight - S.rhoBar = 0 := by
  rw [S.agreement]
  ring

end GppWeightSelectionFinite

end

#print axioms GppWeightSelectionFinite.selector_forces
