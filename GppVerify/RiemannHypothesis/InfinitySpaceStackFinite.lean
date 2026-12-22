/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ParityPairStackFinite
import Mathlib.Tactic

/-!
# Infinity space stack, finite layer

`s = Δ` regardless; mechanism layer. Infinity is the
space of one, reciprocal pairs inside/outside. Finite
form: reciprocal product one, inside maps outside.
-/

noncomputable section

namespace GppInfinitySpaceStackFinite

theorem reciprocal_product {x : ℝ} (h : x ≠ 0) :
    x * (1 / x) = 1 := by
  field_simp

theorem inside_to_outside {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    1 < 1 / x := by
  exact one_lt_one_div h0 h1

end GppInfinitySpaceStackFinite

end

#print axioms GppInfinitySpaceStackFinite.inside_to_outside
