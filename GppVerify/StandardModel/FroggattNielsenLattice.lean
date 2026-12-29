/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import Mathlib.Tactic

/-!
# Froggatt–Nielsen exponent lattice, factor-4 band

Flavour dynamics joint. A U(1) flavour symmetry broken by
`ε = ⟨φ⟩ / Λ ≈ 0.225` with integer charges forces Yukawa entries
`y ∼ ε^{charge}`, eigenvalue hierarchies and CKM mixing as powers of
one scaling ratio. The claim proved here is exactly the exponent
lattice at orders-of-magnitude scope, with the band width
pre-registered in the statement: every one of seven measured
quantities lies within a factor `4` of its lattice power `εⁿ`, for
every `ε ∈ [0.22, 0.23]`. The O(1) coefficients are explicitly not
predicted; a factor-2 band is false (`V_ub` sits a factor `3.1`
below `ε³`); factor 4 is the claim.

Measured inputs as interval hypotheses, PDG values widened well past
quoted errors. CKM magnitudes are scale-free: `V_us ∈ [0.223, 0.227]`,
`V_cb ∈ [0.039, 0.043]`, `V_ub ∈ [0.0034, 0.0042]`. Mass ratios use
PDG quoted masses at their conventional scales — light quarks MS-bar
at `2 GeV`, charm at `m_c`, bottom at `m_b`, top pole — mixed scales,
as the PDG quotes them; at a common `M_Z` scale the ratios move
(`m_c / m_t ≈ 0.0037` there) and these intervals do not cover those
values. The lattice claim is at the conventional-scale scope:
`m_c / m_t ∈ [0.006, 0.009]`, `m_u / m_t ∈ [0.00001, 0.00002]`,
`m_s / m_b ∈ [0.018, 0.026]`, `m_d / m_b ∈ [0.0009, 0.0014]`.
Exponents from charges `Q = (3, 2, 0)`: `V_us ∼ ε¹`, `V_cb ∼ ε²`,
`V_ub ∼ ε³`, `m_c/m_t ∼ ε⁴`, `m_u/m_t ∼ ε⁸`, `m_s/m_b ∼ ε²`,
`m_d/m_b ∼ ε⁴`. All seven counted, none selected after seeing ratios.

Control, quantified at central `ε = 0.225` with central ratios
`meas / εⁿ` of `1.00, 0.81, 0.32, 2.85, 1.98, 0.43, 0.43`: shifting
every exponent by `+1` multiplies ratios by `1/ε ≈ 4.44` and pushes
`3` of `7` outside the factor-4 band; shifting by `-1` multiplies by
`ε` and pushes `5` of `7` outside. The lattice discriminates at this
band width in both directions, asymmetrically; no stronger control
claim is made. Falsifier: any element measured outside its factor-4
band, or charges forced non-integer, kills the mechanism.
-/

noncomputable section

namespace GppFroggattNielsen

/-- Band lemma: a measured quantity in `[lo, hi]` lies within a
factor `4` of `εⁿ` for all `ε ∈ [0.22, 0.23]`, given the endpoint
checks. -/
theorem in_band {ε m lo hi : ℚ} {n : ℕ}
    (hε : 22 / 100 ≤ ε ∧ ε ≤ 23 / 100)
    (hm : lo ≤ m ∧ m ≤ hi)
    (hlo : (23 / 100) ^ n ≤ 4 * lo)
    (hhi : hi ≤ 4 * (22 / 100) ^ n) :
    ε ^ n / 4 ≤ m ∧ m ≤ 4 * ε ^ n := by
  have h1 : (22 / 100 : ℚ) ^ n ≤ ε ^ n :=
    pow_le_pow_left₀ (by norm_num) hε.1 n
  have h2 : ε ^ n ≤ (23 / 100 : ℚ) ^ n :=
    pow_le_pow_left₀ (by linarith [hε.1]) hε.2 n
  constructor <;> linarith

/-- All seven elements inside the pre-registered factor-4 band, over
the whole `ε` interval and the whole measured intervals. -/
theorem all_seven_in_band {ε vus vcb vub mct mutRatio msb mdb : ℚ}
    (hε : 22 / 100 ≤ ε ∧ ε ≤ 23 / 100)
    (hvus : 223 / 1000 ≤ vus ∧ vus ≤ 227 / 1000)
    (hvcb : 39 / 1000 ≤ vcb ∧ vcb ≤ 43 / 1000)
    (hvub : 34 / 10000 ≤ vub ∧ vub ≤ 42 / 10000)
    (hmct : 6 / 1000 ≤ mct ∧ mct ≤ 9 / 1000)
    (hmut : 1 / 100000 ≤ mutRatio ∧ mutRatio ≤ 2 / 100000)
    (hmsb : 18 / 1000 ≤ msb ∧ msb ≤ 26 / 1000)
    (hmdb : 9 / 10000 ≤ mdb ∧ mdb ≤ 14 / 10000) :
    (ε ^ 1 / 4 ≤ vus ∧ vus ≤ 4 * ε ^ 1)
    ∧ (ε ^ 2 / 4 ≤ vcb ∧ vcb ≤ 4 * ε ^ 2)
    ∧ (ε ^ 3 / 4 ≤ vub ∧ vub ≤ 4 * ε ^ 3)
    ∧ (ε ^ 4 / 4 ≤ mct ∧ mct ≤ 4 * ε ^ 4)
    ∧ (ε ^ 8 / 4 ≤ mutRatio ∧ mutRatio ≤ 4 * ε ^ 8)
    ∧ (ε ^ 2 / 4 ≤ msb ∧ msb ≤ 4 * ε ^ 2)
    ∧ (ε ^ 4 / 4 ≤ mdb ∧ mdb ≤ 4 * ε ^ 4) := by
  refine ⟨in_band hε hvus ?_ ?_, in_band hε hvcb ?_ ?_,
    in_band hε hvub ?_ ?_, in_band hε hmct ?_ ?_,
    in_band hε hmut ?_ ?_, in_band hε hmsb ?_ ?_,
    in_band hε hmdb ?_ ?_⟩ <;> norm_num

end GppFroggattNielsen

end

#print axioms GppFroggattNielsen.in_band
#print axioms GppFroggattNielsen.all_seven_in_band
