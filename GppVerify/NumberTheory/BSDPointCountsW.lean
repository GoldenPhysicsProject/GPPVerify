/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; values from Golden Eye's v13 §4 table, recomputed)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Point counts for the elliptic curves 11a1 and 37a1 over `𝔽_p`

The traces of Frobenius `a_p = p + 1 − #E(𝔽_p)` of the two curves of Golden Eye's v13 §4 table, computed as
actual `Finset` cardinalities over `ZMod p × ZMod p` for the generalized Weierstrass equation
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`, at the primes `p ∈ {2, 3, 5, 7, 13, 17, 19, 23}` of good reduction:

* `11a1 : y² + y = x³ − x² − 10x − 20` (conductor 11): `a_2 … a_23 = −2, −1, 1, −2, 4, −2, 0, −1`;
* `37a1 : y² + y = x³ − x` (conductor 37, rank 1): `a_2 … a_23 = −2, −3, −2, −1, −2, 0, 0, 2`.

Each value is a kernel-evaluated cardinality (`decide +kernel`), so the theorems rest on the standard
three axioms. The bad-reduction traces `a_11 = +1` (11a1) and `a_37 = −1` (37a1) are read from the local
factor at the prime of multiplicative reduction, and the table does not include them.
-/

namespace GppBSD

/-- Affine points of `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` over `𝔽_p`. -/
def affinePointsW (p : ℕ) [NeZero p] (a₁ a₂ a₃ a₄ a₆ : ℤ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy =>
    xy.2 ^ 2 + (a₁ : ZMod p) * xy.1 * xy.2 + (a₃ : ZMod p) * xy.2 =
      xy.1 ^ 3 + (a₂ : ZMod p) * xy.1 ^ 2 + (a₄ : ZMod p) * xy.1 + (a₆ : ZMod p))

/-- The trace of Frobenius `a_p = p + 1 − (#affine points + 1)`. -/
def traceW (p : ℕ) [NeZero p] (a₁ a₂ a₃ a₄ a₆ : ℤ) : ℤ :=
  (p : ℤ) + 1 - (((affinePointsW p a₁ a₂ a₃ a₄ a₆).card + 1 : ℕ) : ℤ)

/-! ### 11a1 -/

theorem trace_11a1_2 : traceW 2 (0) (-1) (1) (-10) (-20) = -2 := by decide +kernel
theorem trace_11a1_3 : traceW 3 (0) (-1) (1) (-10) (-20) = -1 := by decide +kernel
theorem trace_11a1_5 : traceW 5 (0) (-1) (1) (-10) (-20) = 1 := by decide +kernel
theorem trace_11a1_7 : traceW 7 (0) (-1) (1) (-10) (-20) = -2 := by decide +kernel
theorem trace_11a1_13 : traceW 13 (0) (-1) (1) (-10) (-20) = 4 := by decide +kernel
theorem trace_11a1_17 : traceW 17 (0) (-1) (1) (-10) (-20) = -2 := by decide +kernel
theorem trace_11a1_19 : traceW 19 (0) (-1) (1) (-10) (-20) = 0 := by decide +kernel
theorem trace_11a1_23 : traceW 23 (0) (-1) (1) (-10) (-20) = -1 := by decide +kernel

/-! ### 37a1 -/

theorem trace_37a1_2 : traceW 2 (0) (0) (1) (-1) (0) = -2 := by decide +kernel
theorem trace_37a1_3 : traceW 3 (0) (0) (1) (-1) (0) = -3 := by decide +kernel
theorem trace_37a1_5 : traceW 5 (0) (0) (1) (-1) (0) = -2 := by decide +kernel
theorem trace_37a1_7 : traceW 7 (0) (0) (1) (-1) (0) = -1 := by decide +kernel
theorem trace_37a1_13 : traceW 13 (0) (0) (1) (-1) (0) = -2 := by decide +kernel
theorem trace_37a1_17 : traceW 17 (0) (0) (1) (-1) (0) = 0 := by decide +kernel
theorem trace_37a1_19 : traceW 19 (0) (0) (1) (-1) (0) = 0 := by decide +kernel
theorem trace_37a1_23 : traceW 23 (0) (0) (1) (-1) (0) = 2 := by decide +kernel

end GppBSD

#print axioms GppBSD.trace_11a1_23
#print axioms GppBSD.trace_37a1_23
