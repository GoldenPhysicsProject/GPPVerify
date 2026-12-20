/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.UntwistedLadderFinite
import Mathlib.Tactic

/-!
# Intertwiner, finite layer

`s = Δ` regardless; mechanism layer. Sole remaining bridge
is concrete intertwiner/e_corr identification in form W
no-go permits. Finite form: intertwiner commutes with
decimation eigenvalue, eigenvalue preserved across bridge,
zero intertwiner excluded by normalization datum.
-/

noncomputable section

namespace GppIntertwinerFinite

/-- Intertwiner datum between eigen sides. -/
structure IntertwinerDatum where
  alphaLeft : ℝ
  alphaRight : ℝ
  intertwines : alphaLeft = alphaRight
  normalized : alphaLeft = 1

theorem alpha_right_eq_one (D : IntertwinerDatum) :
    D.alphaRight = 1 := by
  rw [← D.intertwines]
  exact D.normalized

theorem alpha_left_eq_right (D : IntertwinerDatum) :
    D.alphaLeft = D.alphaRight :=
  D.intertwines

end GppIntertwinerFinite

end

#print axioms GppIntertwinerFinite.alpha_right_eq_one
