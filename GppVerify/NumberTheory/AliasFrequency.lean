/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Alias frequency, finite exact cases

Langlands joint (Daniel, 2026-12-28). Signed alias form stated;
equal, swap and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppAliasFrequency

def alias (f fs : ℝ) : ℝ := f - fs

theorem equal (f : ℝ) : alias f f = 0 := by
  unfold alias
  ring

theorem swap (f fs : ℝ) : alias fs f = -alias f fs := by
  unfold alias
  ring

theorem extract (f fs : ℝ) : alias f fs + fs = f := by
  unfold alias
  ring

end GppAliasFrequency

end

#print axioms GppAliasFrequency.equal
#print axioms GppAliasFrequency.swap
#print axioms GppAliasFrequency.extract
