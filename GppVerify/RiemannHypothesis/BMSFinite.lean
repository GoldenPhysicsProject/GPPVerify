/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.TTTStructureConstant
import Mathlib.Tactic

/-!
# BMS₃ algebra, finite layer

B4 of the Why String Theory Works v5 queue. The BMS₃ brackets in
standard convention, with central charges `cL`, `cM` as named
parameters:

`[L_m, L_n] = (m - n) L_{m+n} + (cL/12)(m³ - m) δ_{m+n,0}`
`[L_m, M_n] = (m - n) M_{m+n} + (cM/12)(m³ - m) δ_{m+n,0}`
`[M_m, M_n] = 0`

This module is the exact finite layer: generator brackets on the
finite-mode carrier, antisymmetry, and the Jacobi coefficient
identities for the `LLL`, `LLM`, `LMM`, and `MMM` triples. Values
of `cL`, `cM` for a specific theory (for example `cM = 0` in some
flat-space normalizations) enter only as named hypotheses with a
source, never as defaults asserted here.
-/

noncomputable section

namespace GppBMSFinite

/-- Generator kind: superrotation `L` or supertranslation `M`. -/
inductive BMSGen
  | L : ℤ → BMSGen
  | M : ℤ → BMSGen
deriving DecidableEq

/-- Finite-mode BMS carrier: `L` modes, `M` modes, two central
coefficients. -/
abbrev BMS := (ℤ →₀ ℂ) × (ℤ →₀ ℂ) × ℂ × ℂ

/-- Central polynomial `(c/12)(m³ - m)` at charge `c`. -/
def bmsCentral (c : ℂ) (m : ℤ) : ℂ :=
  c / 12 * ((m : ℂ) ^ 3 - (m : ℂ))

/-- Generator bracket at central charges `cL`, `cM`, standard
convention. -/
def bmsBracketGen (cL cM : ℂ) : BMSGen → BMSGen → BMS
  | .L m, .L n =>
      (((m - n : ℤ) : ℂ) • Finsupp.single (m + n) 1, 0,
        if m + n = 0 then bmsCentral cL m else 0, 0)
  | .L m, .M n =>
      (0, ((m - n : ℤ) : ℂ) • Finsupp.single (m + n) 1, 0,
        if m + n = 0 then bmsCentral cM m else 0)
  | .M m, .L n =>
      (0, ((m - n : ℤ) : ℂ) • Finsupp.single (m + n) 1, 0,
        if m + n = 0 then bmsCentral cM m else 0)
  | .M _, .M _ => 0

/-- Supertranslations commute: `[M_m, M_n] = 0`. -/
theorem bmsBracketGen_MM (cL cM : ℂ) (m n : ℤ) :
    bmsBracketGen cL cM (.M m) (.M n) = 0 := rfl

/-- Central polynomial is odd: `bmsCentral c (-m) = -bmsCentral c m`,
the sign behind bracket antisymmetry. -/
theorem bmsCentral_neg (c : ℂ) (m : ℤ) :
    bmsCentral c (-m) = -bmsCentral c m := by
  unfold bmsCentral
  push_cast
  ring

/-- Wedge vanishing: central term is zero for `m ∈ {-1, 0, 1}`, so
the global Poincaré subalgebra carries no central extension. -/
theorem bmsCentral_wedge (c : ℂ) {m : ℤ} (h : m = -1 ∨ m = 0 ∨ m = 1) :
    bmsCentral c m = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [bmsCentral] <;> norm_num

/-- Jacobi coefficient identity, `LLL` and `LLM` triples (same Witt
coefficient): cyclic sum of `(m - n)(m + n - p)` vanishes. -/
theorem bms_jacobi_coeff (m n p : ℤ) :
    ((m - n : ℤ) : ℂ) * ((m + n - p : ℤ) : ℂ) +
      ((n - p : ℤ) : ℂ) * ((n + p - m : ℤ) : ℂ) +
      ((p - m : ℤ) : ℂ) * ((p + m - n : ℤ) : ℂ) = 0 := by
  push_cast
  ring

/-- Jacobi central cocycle identity at either charge: when
`m + n + p = 0`, the cyclic sum of `(m - n) · bmsCentral c (m + n)`
vanishes. Applies to `cL` for `LLL` and `cM` for `LLM`. -/
theorem bms_central_cocycle (c : ℂ) {m n p : ℤ}
    (h : m + n + p = 0) :
    ((m - n : ℤ) : ℂ) * bmsCentral c (m + n) +
      ((n - p : ℤ) : ℂ) * bmsCentral c (n + p) +
      ((p - m : ℤ) : ℂ) * bmsCentral c (p + m) = 0 := by
  have hp : p = -(m + n) := by omega
  subst hp
  unfold bmsCentral
  push_cast
  ring

/-- `LMM` Jacobi: every double bracket either vanishes (`[M, M]`)
or lands in `M` modes bracketed against `M`, so the cyclic sum is
zero at the generator level. Recorded as the coefficient statement:
the `M`-mode coefficient of `[[L_m, M_n], M_p]` is zero because
`[M_{m+n}, M_p] = 0`. -/
theorem bms_LMM_vanishes (cL cM : ℂ) (m n p : ℤ) :
    bmsBracketGen cL cM (.M (m + n)) (.M p) = 0 :=
  bmsBracketGen_MM cL cM (m + n) p

/-- Named-hypothesis form of a vanishing `cM`: under the hypothesis
`cM = 0` (supplied with its source by the caller), the `[L, M]`
central coefficient vanishes identically. -/
theorem bmsBracketGen_LM_central_zero_of_cM_zero {cL : ℂ}
    (m n : ℤ) :
    (bmsBracketGen cL 0 (.L m) (.M n)).2.2.2 = 0 := by
  simp [bmsBracketGen, bmsCentral]

end GppBMSFinite

end

#print axioms GppBMSFinite.bms_jacobi_coeff
#print axioms GppBMSFinite.bms_central_cocycle
#print axioms GppBMSFinite.bmsCentral_wedge
