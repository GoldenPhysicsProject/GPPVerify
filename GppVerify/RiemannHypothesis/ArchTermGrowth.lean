/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.DiagonalGrowth
import Mathlib.Tactic

/-!
# Archimedean term growth form

The diagonal growth the cancellation needs has exact form:
archimedean diagonal at least a logarithmic main term minus a
constant (`ArchLogGrowth`), which then bounds the
prime-minus-diagonal difference above whenever prime energy is at
most the same logarithmic main term plus a constant
(`prime_sub_arch_le_of_growth`).  Heuristic reading: the
archimedean weight grows like the logarithm of frequency, so its
diagonal carries logarithmic growth matching prime energy;
deriving `ArchLogGrowth` from the archimedean term itself is the
named obligation.  Heuristic reading: shifted control fails prime-lag matching
earlier, at the prime step.
-/

noncomputable section

namespace GppArchTermGrowth

/-- Logarithmic lower growth of archimedean diagonal. -/
def ArchLogGrowth (arch : ℕ → ℝ) (c bound : ℝ) : Prop :=
  ∀ N : ℕ, c * Real.log (N : ℝ) - bound ≤ arch N

/-- Matching log bounds bound prime-minus-diagonal difference. -/
theorem prime_sub_arch_le_of_growth
    (arch prime : ℕ → ℝ) {c boundA boundP : ℝ}
    (harch : ArchLogGrowth arch c boundA)
    (hprime : ∀ N : ℕ, prime N ≤ c * Real.log (N : ℝ) + boundP) (N : ℕ) :
    prime N - arch N ≤ boundA + boundP := by
  have h1 := harch N
  have h2 := hprime N
  linarith

/-- Growth form is monotone in constant. -/
theorem archLogGrowth_mono_bound
    (arch : ℕ → ℝ) {c bound bound' : ℝ}
    (h : ArchLogGrowth arch c bound) (hbound : bound ≤ bound') :
    ArchLogGrowth arch c bound' := by
  intro N
  have hN := h N
  linarith

end GppArchTermGrowth

end

#print axioms GppArchTermGrowth.prime_sub_arch_le_of_growth
#print axioms GppArchTermGrowth.archLogGrowth_mono_bound
