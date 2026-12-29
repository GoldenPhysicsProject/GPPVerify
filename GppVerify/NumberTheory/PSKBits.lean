/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.Tactic

/-!
# PSK bits, finite exact cases

Langlands joint (Daniel, 2026-12-28). Bits values stated;
BPSK, QPSK and control cases exact. Information prose only.
-/

noncomputable section

namespace GppPSKBits

def bpsk : ℕ := 1
def qpsk : ℕ := 2

theorem bpsk_case : bpsk = 1 := rfl

theorem qpsk_case : qpsk = 2 := rfl

theorem control : qpsk ≠ bpsk := by
  unfold qpsk bpsk
  norm_num

end GppPSKBits

end

#print axioms GppPSKBits.bpsk_case
#print axioms GppPSKBits.qpsk_case
#print axioms GppPSKBits.control
