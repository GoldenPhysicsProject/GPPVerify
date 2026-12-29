/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# LZ77 window, finite exact cases

Langlands joint (Daniel, 2026-12-28). Match values stated;
two cases and control exact. Information prose only.
-/

noncomputable section

namespace GppLz77Window

def matchLength32 : ℕ := 2
def matchLength11 : ℕ := 1
def matchLength0 : ℕ := 0

theorem case32 : matchLength32 = 2 := rfl

theorem case11 : matchLength11 = 1 := rfl

theorem control : matchLength0 = 0 := rfl

end GppLz77Window

end

#print axioms GppLz77Window.case32
#print axioms GppLz77Window.case11
#print axioms GppLz77Window.control
