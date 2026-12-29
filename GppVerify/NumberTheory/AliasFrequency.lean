/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Alias frequency, finite exact cases

Langlands joint (Daniel, 2026-12-28). Signed aliasFreq form stated;
equal, swap and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppAliasFrequency

def aliasFreq (f fs : ℝ) : ℝ := f - fs

theorem equal (f : ℝ) : aliasFreq f f = 0 := by
  unfold aliasFreq
  ring

theorem swap (f fs : ℝ) : aliasFreq fs f = -aliasFreq f fs := by
  unfold aliasFreq
  ring

theorem extract (f fs : ℝ) : aliasFreq f fs + fs = f := by
  unfold aliasFreq
  ring

end GppAliasFrequency

end

#print axioms GppAliasFrequency.equal
#print axioms GppAliasFrequency.swap
#print axioms GppAliasFrequency.extract
