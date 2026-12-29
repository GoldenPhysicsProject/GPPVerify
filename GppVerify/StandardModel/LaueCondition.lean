/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Laue magnitude, finite exact form

Dynamics joint (Daniel, 2026-12-28). Magnitude form stated;
backscatter, forward, doubling and bound exact. Reciprocal
lattice prose only.
-/

noncomputable section

namespace GppLaue

def magnitude (k s : ℝ) : ℝ := 2 * k * s

theorem backscatter (k : ℝ) : magnitude k 1 = 2 * k := by
  unfold magnitude
  ring

theorem forward (k : ℝ) : magnitude k 0 = 0 := by
  unfold magnitude
  ring

theorem doubling (k s : ℝ) :
    magnitude (2 * k) s = 2 * magnitude k s := by
  unfold magnitude
  ring

theorem bound {k s : ℝ} (hk : 0 ≤ k) (hs : s ≤ 1) :
    magnitude k s ≤ 2 * k := by
  unfold magnitude
  nlinarith

end GppLaue

end

#print axioms GppLaue.backscatter
#print axioms GppLaue.forward
#print axioms GppLaue.doubling
#print axioms GppLaue.bound
