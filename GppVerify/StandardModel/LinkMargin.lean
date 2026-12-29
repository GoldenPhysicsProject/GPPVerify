/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Link margin, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Difference form stated;
equal, double and control cases exact. Optics prose only.
-/

noncomputable section

namespace GppLinkMargin

def margin (received required : ℝ) : ℝ := received - required

theorem equal (x : ℝ) : margin x x = 0 := by
  unfold margin
  ring

theorem double (x : ℝ) : margin (2 * x) x = x := by
  unfold margin
  ring

theorem control (x : ℝ) : margin x 0 = x := by
  unfold margin
  ring

end GppLinkMargin

end

#print axioms GppLinkMargin.equal
#print axioms GppLinkMargin.double
#print axioms GppLinkMargin.control
