/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Dark current, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Total form stated;
signal, dark and equal cases exact. Optics prose only.
-/

noncomputable section

namespace GppDarkCurrent

def total (signal dark : ℝ) : ℝ := signal + dark

theorem signal_zero (dark : ℝ) : total 0 dark = dark := by
  unfold total
  ring

theorem dark_zero (signal : ℝ) : total signal 0 = signal := by
  unfold total
  ring

theorem equal (dark : ℝ) : total dark dark = 2 * dark := by
  unfold total
  ring

end GppDarkCurrent

end

#print axioms GppDarkCurrent.signal_zero
#print axioms GppDarkCurrent.dark_zero
#print axioms GppDarkCurrent.equal
