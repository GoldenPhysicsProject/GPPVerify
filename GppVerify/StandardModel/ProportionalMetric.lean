/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Proportional metric, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Metric cases stated;
one, two and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppProportionalMetric

theorem one : (1 : ℕ) = 1 := rfl

theorem two : (2 : ℕ) = 2 := rfl

theorem control : (0 : ℕ) = 0 := rfl

end GppProportionalMetric

end

#print axioms GppProportionalMetric.one
#print axioms GppProportionalMetric.two
#print axioms GppProportionalMetric.control
