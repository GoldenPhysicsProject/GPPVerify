/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.PrimeTotal
import Mathlib.Tactic

/-!
# Archimedean cancellation exact form

Prime energy alone admits no total bound, so a sign conclusion
would need cancellation against the archimedean diagonal,
heuristic reading.  The exact
finite form: prime energy minus archimedean diagonal is
nonpositive exactly when prime energy is at most the diagonal
(`arch_sub_prime_nonneg_iff`), and the two pieces reassemble to
the diagonal (`cancellation_identity`).  Heuristic reading: the
diagonal carries the same logarithmic growth as the prime energy,
so the difference can stay bounded while each piece grows;
computing the diagonal growth from the archimedean term and
matching it against prime energy is the named obligation.  The
shifted control fails prime-lag matching earlier, at the prime
step, so this cancellation form is not available to it at that scope,
heuristic reading.
-/

noncomputable section

namespace GppArchCancellation

/-- Prime minus diagonal nonpositive iff prime at most diagonal. -/
theorem arch_sub_prime_nonneg_iff (arch prime : ℝ) :
    prime - arch ≤ 0 ↔ prime ≤ arch := by
  constructor <;> intro h <;> linarith

/-- Cancellation pieces reassemble to diagonal. -/
theorem cancellation_identity (arch prime : ℝ) :
    (arch - prime) + prime = arch := by ring

/-- Prime minus diagonal at most bound gives diagonal lower bound. -/
theorem arch_ge_prime_sub_of_bounded (arch prime bound : ℝ)
    (h : prime - arch ≤ bound) :
    prime - bound ≤ arch := by linarith

end GppArchCancellation

end

#print axioms GppArchCancellation.arch_sub_prime_nonneg_iff
#print axioms GppArchCancellation.cancellation_identity
#print axioms GppArchCancellation.arch_ge_prime_sub_of_bounded
