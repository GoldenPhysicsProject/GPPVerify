/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# Parity bits, finite exact cases

Langlands joint (Daniel, 2026-12-28). Count form stated;
Hamming, zero-parity and extraction cases exact. Information prose only.
-/

noncomputable section

namespace GppParityBits

def total (k parity : ℕ) : ℕ := k + parity

theorem hamming : total 4 3 = 7 := rfl

theorem zero_parity (k : ℕ) : total k 0 = k := by
  unfold total
  ring

theorem extract (k parity : ℕ) : total k parity - k = parity := by
  unfold total
  omega

end GppParityBits

end

#print axioms GppParityBits.hamming
#print axioms GppParityBits.zero_parity
#print axioms GppParityBits.extract
