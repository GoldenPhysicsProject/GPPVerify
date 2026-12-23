/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.HaarDecimationStackFinite
import Mathlib.Tactic

/-!
# Q lag stack, finite layer

`s = Δ` regardless; mechanism layer. Q lag difference,
self zero, shadow sign. Finite form.
-/

noncomputable section

namespace GppQlagStackFinite

/-- Q lag datum. -/
def qLag (a b : ℝ) : ℝ :=
  a - b

theorem qLag_self (a : ℝ) :
    qLag a a = 0 := by
  unfold qLag
  ring

theorem qLag_shadow (a b : ℝ) :
    qLag b a = - qLag a b := by
  unfold qLag
  ring

end GppQlagStackFinite

end

#print axioms GppQlagStackFinite.qLag_self
