/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Beat frequency, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Difference form stated;
equal, swap and extraction cases exact. Wave prose only.
-/

noncomputable section

namespace GppBeatFrequency

def beat (f1 f2 : ℝ) : ℝ := f1 - f2

theorem equal (f : ℝ) : beat f f = 0 := by
  unfold beat
  ring

theorem swap (f1 f2 : ℝ) : beat f2 f1 = -beat f1 f2 := by
  unfold beat
  ring

theorem extract (f1 f2 : ℝ) : beat f1 f2 + f2 = f1 := by
  unfold beat
  ring

end GppBeatFrequency

end

#print axioms GppBeatFrequency.equal
#print axioms GppBeatFrequency.swap
#print axioms GppBeatFrequency.extract
