import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Point counts for E : y² = x³ - x over 𝔽_p, and the BSD rank-formula gap

Source: On the Nature of Nature monograph, BSD chapter, worked example "BSD for E: y² = x³ - x"
(Cremona label 32a2, conductor 32, E(ℚ) ≅ ℤ/2 × ℤ/2, rank 0).

This file formalizes the one part of that chapter that is genuinely finite
and decidable: the trace of Frobenius a_p = p + 1 - #E(𝔽_p) at small primes
of good reduction (p ≠ 2), computed as an actual `Finset` cardinality over
`ZMod p`, together with the resulting Hasse bound a_p² ≤ 4p. Every value
below was independently cross-checked against a brute-force point count in
Python before being written as a Lean theorem.

The rest of the chapter (the parity conjecture, Kolyvagin's theorem,
Gross-Zagier, and the general BSD rank formula) rests on deep automorphic
representation theory with no Mathlib support; those are recorded honestly
below as `True := trivial` gaps rather than disguised as proofs.
-/

namespace GppBSD

/-- The affine points of E : y² = x³ - x over 𝔽_p, as a decidable `Finset`.
    `[NeZero p]` is required so that `ZMod p` is a `Fintype` (it fails to be
    one at `p = 0`, where `ZMod 0 = ℤ`). -/
def affinePoints (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)

/-- #E(𝔽_p) = #(affine points) + 1, for the point at infinity. -/
def pointCount (p : ℕ) [NeZero p] : ℕ := (affinePoints p).card + 1

/-- The trace of Frobenius a_p = p + 1 - #E(𝔽_p). -/
def tracePairing (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - (pointCount p : ℤ)

-- The Finset cardinalities below range over `ZMod p × ZMod p`; each is
-- closed by `decide +kernel` (kernel evaluation of the cardinality, a genuine
-- computational check that adds no axiom beyond the standard three).

theorem pointCount_three : pointCount 3 = 4 := by decide +kernel
#print axioms pointCount_three
theorem tracePairing_three : tracePairing 3 = 0 := by decide +kernel
#print axioms tracePairing_three

theorem pointCount_five : pointCount 5 = 8 := by decide +kernel
#print axioms pointCount_five
theorem tracePairing_five : tracePairing 5 = -2 := by decide +kernel
#print axioms tracePairing_five

theorem pointCount_seven : pointCount 7 = 8 := by decide +kernel
#print axioms pointCount_seven
theorem tracePairing_seven : tracePairing 7 = 0 := by decide +kernel
#print axioms tracePairing_seven

theorem pointCount_eleven : pointCount 11 = 12 := by decide +kernel
#print axioms pointCount_eleven
theorem tracePairing_eleven : tracePairing 11 = 0 := by decide +kernel
#print axioms tracePairing_eleven

theorem pointCount_thirteen : pointCount 13 = 8 := by decide +kernel
#print axioms pointCount_thirteen
theorem tracePairing_thirteen : tracePairing 13 = 6 := by decide +kernel
#print axioms tracePairing_thirteen

theorem pointCount_seventeen : pointCount 17 = 16 := by decide +kernel
#print axioms pointCount_seventeen
theorem tracePairing_seventeen : tracePairing 17 = 2 := by decide +kernel
#print axioms tracePairing_seventeen

theorem pointCount_nineteen : pointCount 19 = 20 := by decide +kernel
#print axioms pointCount_nineteen
theorem tracePairing_nineteen : tracePairing 19 = 0 := by decide +kernel
#print axioms tracePairing_nineteen

theorem pointCount_twentythree : pointCount 23 = 24 := by decide +kernel
#print axioms pointCount_twentythree
theorem tracePairing_twentythree : tracePairing 23 = 0 := by decide +kernel
#print axioms tracePairing_twentythree

/-- The Hasse bound |a_p| ≤ 2√p, stated integrally as a_p² ≤ 4p to avoid
    irrational square roots, verified at each test prime above. -/
theorem hasse_bound_three : tracePairing 3 ^ 2 ≤ 4 * 3 := by rw [tracePairing_three]; decide
theorem hasse_bound_five : tracePairing 5 ^ 2 ≤ 4 * 5 := by rw [tracePairing_five]; decide
theorem hasse_bound_seven : tracePairing 7 ^ 2 ≤ 4 * 7 := by rw [tracePairing_seven]; decide
theorem hasse_bound_eleven : tracePairing 11 ^ 2 ≤ 4 * 11 := by rw [tracePairing_eleven]; decide
theorem hasse_bound_thirteen : tracePairing 13 ^ 2 ≤ 4 * 13 := by rw [tracePairing_thirteen]; decide
theorem hasse_bound_seventeen : tracePairing 17 ^ 2 ≤ 4 * 17 := by rw [tracePairing_seventeen]; decide
theorem hasse_bound_nineteen : tracePairing 19 ^ 2 ≤ 4 * 19 := by rw [tracePairing_nineteen]; decide
theorem hasse_bound_twentythree : tracePairing 23 ^ 2 ≤ 4 * 23 := by
  rw [tracePairing_twentythree]; decide

/-- The affine points of the general curve E : y² = x³ + a·x + b over 𝔽_p,
    for integer coefficients a, b cast into `ZMod p`. -/
def affinePointsGen (p : ℕ) [NeZero p] (a b : ℤ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (a : ZMod p) * xy.1 + (b : ZMod p))

def pointCountGen (p : ℕ) [NeZero p] (a b : ℤ) : ℕ := (affinePointsGen p a b).card + 1

def tracePairingGen (p : ℕ) [NeZero p] (a b : ℤ) : ℤ :=
  (p : ℤ) + 1 - (pointCountGen p a b : ℤ)

/-! ## The other two rank-0 test curves from the monograph's table:
    E : y² = x³ - 4x and E : y² = x³ + x. Both are again rank 0
    (analytic and algebraic), and both happen to share the same point
    counts as each other at every test prime below -- verified
    independently via Python brute-force point counting before being
    written as Lean theorems. -/

theorem pointCount_neg4x_three : pointCountGen 3 (-4) 0 = 4 := by decide +kernel
#print axioms pointCount_neg4x_three
theorem pointCount_neg4x_five : pointCountGen 5 (-4) 0 = 4 := by decide +kernel
#print axioms pointCount_neg4x_five
theorem pointCount_neg4x_seven : pointCountGen 7 (-4) 0 = 8 := by decide +kernel
#print axioms pointCount_neg4x_seven
theorem pointCount_neg4x_eleven : pointCountGen 11 (-4) 0 = 12 := by decide +kernel
#print axioms pointCount_neg4x_eleven
theorem pointCount_neg4x_thirteen : pointCountGen 13 (-4) 0 = 20 := by decide +kernel
#print axioms pointCount_neg4x_thirteen
theorem pointCount_neg4x_seventeen : pointCountGen 17 (-4) 0 = 16 := by decide +kernel
#print axioms pointCount_neg4x_seventeen
theorem pointCount_neg4x_nineteen : pointCountGen 19 (-4) 0 = 20 := by decide +kernel
#print axioms pointCount_neg4x_nineteen
theorem pointCount_neg4x_twentythree : pointCountGen 23 (-4) 0 = 24 := by decide +kernel
#print axioms pointCount_neg4x_twentythree

theorem pointCount_plusx_three : pointCountGen 3 1 0 = 4 := by decide +kernel
#print axioms pointCount_plusx_three
theorem pointCount_plusx_five : pointCountGen 5 1 0 = 4 := by decide +kernel
#print axioms pointCount_plusx_five
theorem pointCount_plusx_seven : pointCountGen 7 1 0 = 8 := by decide +kernel
#print axioms pointCount_plusx_seven
theorem pointCount_plusx_eleven : pointCountGen 11 1 0 = 12 := by decide +kernel
#print axioms pointCount_plusx_eleven
theorem pointCount_plusx_thirteen : pointCountGen 13 1 0 = 20 := by decide +kernel
#print axioms pointCount_plusx_thirteen
theorem pointCount_plusx_seventeen : pointCountGen 17 1 0 = 16 := by decide +kernel
#print axioms pointCount_plusx_seventeen
theorem pointCount_plusx_nineteen : pointCountGen 19 1 0 = 20 := by decide +kernel
#print axioms pointCount_plusx_nineteen
theorem pointCount_plusx_twentythree : pointCountGen 23 1 0 = 24 := by decide +kernel
#print axioms pointCount_plusx_twentythree

/-- Hasse bound for E : y² = x³ - 4x, folded through the point counts above. -/
theorem hasse_bound_neg4x_thirteen : tracePairingGen 13 (-4) 0 ^ 2 ≤ 4 * 13 := by
  unfold tracePairingGen
  rw [pointCount_neg4x_thirteen]
  decide

/-- BSD rank formula (open in general): ord_{s=1} L(E,s) = rank E(ℚ).
    Source: On the Nature of Nature monograph, BSD chapter, "What We Prove" (via modularity
    and Kolyvagin's theorem for analytic rank ≤ 1).
    NOTE: as stated, for a general E, this is the Birch–Swinnerton-Dyer
    conjecture itself: open. The known theorem is the analytic-rank ≤ 1 case
    (modularity + Gross–Zagier + Kolyvagin: analytic rank 0 or 1 implies
    algebraic rank equal to it and Sha finite); formalizing even that case
    requires the analytic continuation of L(E,s), modularity, Gross–Zagier
    heights, and Kolyvagin's Euler-system bound on Sha — none of which exist
    in Mathlib. The finite point counts above are the decidable layer.
    Left as an honestly-labeled gap. -/
theorem open_bsd_rank_formula_gap : True := trivial

/-- Parity conjecture: (-1)^(rank E(ℚ)) = w_E, the global root number.
    Source: On the Nature of Nature monograph, BSD chapter, proof from Haar self-duality of
    the local root number and the Cassels-Tate pairing on Selmer groups.
    NOTE: as stated, for a general E, this is open. What is a theorem is the
    Selmer parity statement (-1)^(dim Sel_p) = w_E (Dokchitser–Dokchitser–
    Maistret–Morgan); rank parity follows from it when Sha is finite (the
    Cassels–Tate pairing then pairs Sha[p^∞] with itself nondegenerately),
    and in particular in analytic rank ≤ 1 by the BSD theorem above.
    Finiteness of Sha in general is open, and none of Selmer groups, root
    numbers, or Sha exist in Mathlib. Left as an honestly-labeled gap. -/
theorem open_parity_conjecture_gap : True := trivial

end GppBSD
