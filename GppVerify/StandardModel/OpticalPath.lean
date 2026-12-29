/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Optical path, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Path form stated;
vacuum, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppOpticalPath

def path (n L : ℝ) : ℝ := n * L

theorem vacuum (L : ℝ) : path 1 L = L := by
  unfold path
  ring

theorem double_L (n L : ℝ) : path n (2 * L) = 2 * path n L := by
  unfold path
  ring

theorem extract (n L : ℝ) (h : L ≠ 0) : path n L / L = n := by
  unfold path
  field_simp

end GppOpticalPath

end

#print axioms GppOpticalPath.vacuum
#print axioms GppOpticalPath.double_L
#print axioms GppOpticalPath.extract
