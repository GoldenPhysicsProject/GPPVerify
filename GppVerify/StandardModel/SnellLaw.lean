/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Snell law, finite exact cases

Dynamics joint (Daniel, 2026-12-28). Refracted sine form stated;
equal, doubling and extraction cases exact. Optics prose only.
-/

noncomputable section

namespace GppSnellLaw

def sine2 (n1 n2 s1 : ℝ) : ℝ := (n1 / n2) * s1

theorem equal (n s1 : ℝ) (h : n ≠ 0) : sine2 n n s1 = s1 := by
  unfold sine2
  field_simp

theorem double_n2 (n1 n2 s1 : ℝ) : sine2 n1 (2 * n2) s1 = sine2 n1 n2 s1 / 2 := by
  unfold sine2
  ring

theorem extract (n1 n2 s1 : ℝ) (h : n2 ≠ 0) : n2 * sine2 n1 n2 s1 = n1 * s1 := by
  unfold sine2
  field_simp
  ring

end GppSnellLaw

end

#print axioms GppSnellLaw.equal
#print axioms GppSnellLaw.double_n2
#print axioms GppSnellLaw.extract
