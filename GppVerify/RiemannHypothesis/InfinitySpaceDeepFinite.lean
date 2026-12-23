/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ParityPairDeepFinite
import Mathlib.Tactic

/-!
# Infinity space deep, finite layer

`s = Δ` regardless; mechanism layer. Reciprocal
inside maps outside. Finite form.
-/

noncomputable section

namespace GppInfinitySpaceDeepFinite

theorem reciprocal_outside (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    1 < 1 / x :=
  one_lt_one_div h0 h1

end GppInfinitySpaceDeepFinite

end

#print axioms GppInfinitySpaceDeepFinite.reciprocal_outside
