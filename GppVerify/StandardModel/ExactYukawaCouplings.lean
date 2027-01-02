import Mathlib.Tactic

/-!
# Exact diagonal Yukawa couplings on round Gr(2,4): 1, 1/2, 3/2, 3/2

Source computation: `exact_yukawa_computation_17_0wbv.py` (Daniel's file,
2027-01-02). That script found, by floating-point eigenspace extraction in
SU(4) tensor representations, diagonal Yukawa matrix elements
`Y = ⟨V|E₀₂|Q⟩` equal to `1, 1/2, 3/2` for the sectors
`R₀ = (1,0,0)`, `R₁ = (0,1,1)`, `R₂ = (2,0,1)`, and two singular values
both `3/2` for `R₃ = (1,2,0)`, whose `(1/2,0)` and `(0,1/2)` K-types occur
with multiplicity two. This module replaces the floating-point extraction
with explicit rational vectors and exact rational arithmetic: every vector
below is checked, by kernel computation, to be an eigenvector of the SU(4)
Casimir at the stated eigenvalue, an eigenvector of the two
`SU(2) × SU(2)` K-type Casimirs at the stated eigenvalues, and supported
on states of the stated weight. The couplings, norms, Gram matrices and
the multiplicity-two singular-value identity are then exact rational
identities. No floating point and no tolerance appears anywhere.

## The finite model

A tensor state of `V^⊗n_low ⊗ (V*)^⊗n_up` (with `V = ℂ⁴`) is encoded by a
natural number whose base-4 digits are the tensor indices: digit `i` is
the index at position `i`, positions `0, …, n_low - 1` are covariant
(lower) and the remaining positions contravariant (upper). A vector is a
sparse list of `(state, coefficient)` pairs over `ℤ` (vectors are
scaled by 2 or 3 where needed to clear denominators; normalized
couplings are unchanged by scaling); `normalize` puts it
in canonical form (sorted by state, like terms combined, zeros dropped),
so equality of normalized lists is equality of vectors in this basis.

The generator `E_ab` acts on a basis state as in the source script: at a
lower position holding index `b` it replaces it by `a`; at an upper
position holding index `a` it replaces it by `b` with a minus sign (the
dual representation action `-E_abᵀ`). The SU(4) Casimir is the script's
normalization
`C₂ = (1/2)(Σ_{a≠b} E_ab E_ba + Σ_{k,l} (A₃⁻¹)_{kl} H_k H_l)`
(formalized as `8C₂` to stay in integer arithmetic),
`H_k = E_kk - E_{k+1,k+1}`, and the K-type Casimirs for the
`SU(2) × SU(2)` on index pairs `(0,1)` and `(2,3)` are
`E_ab E_ba + E_ba E_ab + (1/2)(E_aa - E_bb)²` (formalized doubled), so a
`(1/2, 0)` K-type has doubled eigenvalues `(3, 0)` and a `(0, 1/2)`
K-type has `(0, 3)`.
The V-type vectors have weight `(3,-1,-1,-1)/4` and the Q-type vectors
weight `(-1,-1,3,-1)/4` (weights are stored multiplied by 4, as integers).

## Exact scope

What is proved: the explicit vectors below are Casimir/K-type/weight
eigenvectors at the stated eigenvalues in the stated tensor
representations, and their normalized `E₀₂` couplings are exactly
`1, 1/2, 3/2`, with both singular values on the exhibited two-dimensional
R₃ V/Q spans exactly `3/2`. The remaining named assertions are the
script's multiplicity count (no further K-type multiplicity beyond the
exhibited vectors), the identification of the four sectors with
generations, and the mass-hierarchy statement — the values
themselves show the round-geometry couplings are all of order one
(largest/smallest ratio exactly 3), so hierarchy, if it comes, comes from
deformation of the geometry, which is a separate named assertion.
-/

namespace GppExactYukawa

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- A sparse vector in a tensor basis: `(state, coefficient)` pairs, the
    state encoded in base 4 as described above. -/
abbrev Sparse := List (Nat × ℤ)

/-- The index at position `i` of a base-4 encoded state. -/
def digit (s i : Nat) : Nat := (s / 4 ^ i) % 4

/-- Replace the index at position `i` by `d`. -/
def setDigit (s i d : Nat) : Nat := s - digit s i * 4 ^ i + d * 4 ^ i

/-- Insert one term into a sorted sparse vector, combining like terms and
    dropping zeros. -/
def insertTerm (p : Nat × ℤ) : Sparse → Sparse
  | [] => if p.2 = 0 then [] else [p]
  | (t, d) :: v =>
      if p.2 = 0 then (t, d) :: v
      else if p.1 = t then
        if p.2 + d = 0 then v else (t, p.2 + d) :: v
      else if p.1 < t then p :: (t, d) :: v
      else (t, d) :: insertTerm p v

/-- Canonical form of a sparse vector: sorted, combined, zero-free. -/
def normalize (v : Sparse) : Sparse := v.foldr insertTerm []

/-- Scale a sparse vector. -/
def scale (c : ℤ) (v : Sparse) : Sparse := v.map (fun p => (p.1, c * p.2))

/-- The action of the generator `E_ab` on one basis state, summed over
    positions: lower positions `b ↦ a`, upper positions `a ↦ -b`. -/
def genState (n nLow a b s : Nat) : Sparse :=
  (List.range n).flatMap (fun i =>
    if i < nLow then
      if digit s i = b then [(setDigit s i a, 1)] else []
    else if digit s i = a then [(setDigit s i b, -1)] else [])

/-- The action of `E_ab` on a sparse vector, in canonical form. -/
def gen (n nLow a b : Nat) (v : Sparse) : Sparse :=
  normalize (v.flatMap (fun p => (genState n nLow a b p.1).map
    (fun q => (q.1, p.2 * q.2))))

/-- The diagonal generator `H_k = E_kk - E_{k+1,k+1}`. -/
def hGen (n nLow k : Nat) (v : Sparse) : Sparse :=
  normalize (gen n nLow k k v ++ scale (-1) (gen n nLow (k + 1) (k + 1) v))

/-- Four times the inverse Cartan matrix of `A₃`, as a coefficient
    lookup (integer arithmetic throughout). -/
def cartanInv4 : Nat → Nat → ℤ
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
  | _, _ => 0

/-- Eight times the SU(4) Casimir in the source script's normalization,
    so all coefficients are integers: `8C₂ = 4 Σ_{a≠b} E_ab E_ba +
    Σ_{k,l} (4A₃⁻¹)_{kl} H_k H_l`. Eigenvalues below are `8C₂` values
    `15, 39, 55, 71`. -/
def casimir8 (n nLow : Nat) (v : Sparse) : Sparse :=
  normalize (
    scale 4 (normalize ([0, 1, 2, 3].flatMap (fun a =>
      [0, 1, 2, 3].flatMap (fun b =>
        if a = b then [] else gen n nLow a b (gen n nLow b a v))))) ++
    normalize ([0, 1, 2].flatMap (fun k => [0, 1, 2].flatMap (fun l =>
      scale (cartanInv4 k l) (hGen n nLow k (hGen n nLow l v))))))

/-- Twice the K-type Casimir for the SU(2) on the index pair `(a, b)`:
    `2(E_ab E_ba + E_ba E_ab) + (E_aa - E_bb)²`; eigenvalue `3` on a
    doublet, `0` on a singlet. -/
def kCasimir2 (n nLow a b : Nat) (v : Sparse) : Sparse :=
  normalize (
    scale 2 (gen n nLow a b (gen n nLow b a v)) ++
    scale 2 (gen n nLow b a (gen n nLow a b v)) ++
    gen n nLow a a (gen n nLow a a v) ++
    scale (-1) (gen n nLow a a (gen n nLow b b v)) ++
    scale (-1) (gen n nLow b b (gen n nLow a a v)) ++
    gen n nLow b b (gen n nLow b b v))

/-- Weight of a state, multiplied by 4: for each index value, four times
    (lower count minus upper count) minus the total lower-minus-upper
    count, matching the script's centering. -/
def weight4 (n nLow s : Nat) : List Int :=
  [0, 1, 2, 3].map (fun a =>
    let cnt := ((List.range n).map (fun i =>
      if digit s i = a then (if i < nLow then (1 : Int) else -1) else 0)).sum
    let tot := ((List.range n).map (fun i =>
      if i < nLow then (1 : Int) else -1)).sum
    4 * cnt - tot)

/-- Every support state of `v` has weight `w` (times 4). -/
def supportedOnWeight (n nLow : Nat) (w : List Int) (v : Sparse) : Bool :=
  v.all (fun p => weight4 n nLow p.1 == w)

/-- Coefficient of state `s` in a sparse vector. -/
def coeff (v : Sparse) (s : Nat) : ℤ :=
  (v.filter (fun p => p.1 = s)).map Prod.snd |>.sum

/-- Standard inner product of sparse vectors in the tensor basis. -/
def dot (v w : Sparse) : ℤ :=
  (v.map (fun p => p.2 * coeff w p.1)).sum

/-- Squared norm. -/
def normSq (v : Sparse) : ℤ := dot v v

/-- The (unnormalized) diagonal Yukawa matrix element `⟨v|E₀₂|q⟩`. -/
def coupling (n nLow : Nat) (v q : Sparse) : ℤ := dot v (gen n nLow 0 2 q)


/-! ### R₀ = (1,0,0) in V (n = 1, nLow = 1), Casimir 15/8 -/

/-- Explicit V-type vector, R₀ = (1,0,0) in V (n = 1, nLow = 1), Casimir 15/8. -/
def r0V : Sparse :=
  [(0, (1 : ℤ))]

/-- Explicit Q-type vector, R₀ = (1,0,0) in V (n = 1, nLow = 1), Casimir 15/8. -/
def r0Q : Sparse :=
  [(2, (1 : ℤ))]

/-! ### R₁ = (0,1,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 39/8 -/

/-- Explicit V-type vector, R₁ = (0,1,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 39/8. -/
def r1V : Sparse :=
  [(17, (-2 : ℤ)), (20, (2 : ℤ)), (34, (1 : ℤ)), (40, (-1 : ℤ)), (51, (1 : ℤ)), (60, (-1 : ℤ))]

/-- Explicit Q-type vector (scaled by 2 to clear denominators), R₁ = (0,1,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 39/8. -/
def r1Q : Sparse :=
  [(2, (1 : ℤ)), (8, (-1 : ℤ)), (22, (1 : ℤ)), (25, (-1 : ℤ)), (59, (2 : ℤ)), (62, (-2 : ℤ))]

/-! ### R₂ = (2,0,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 55/8 -/

/-- Explicit V-type vector (scaled by 3 to clear denominators), R₂ = (2,0,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 55/8. -/
def r2V : Sparse :=
  [(0, (-4 : ℤ)), (17, (-2 : ℤ)), (20, (-2 : ℤ)), (34, (3 : ℤ)), (40, (3 : ℤ)), (51, (3 : ℤ)), (60, (3 : ℤ))]

/-- Explicit Q-type vector (scaled by 2 to clear denominators), R₂ = (2,0,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 55/8. -/
def r2Q : Sparse :=
  [(2, (-3 : ℤ)), (8, (-3 : ℤ)), (22, (-3 : ℤ)), (25, (-3 : ℤ)), (42, (4 : ℤ)), (59, (2 : ℤ)), (62, (2 : ℤ))]

/-! ### R₃ = (1,2,0) in V⊗V⊗V⊗V*⊗V* (n = 5, nLow = 3), Casimir 71/8, K-type multiplicity two -/

/-- Explicit V-type vector, R₃ = (1,2,0) in V⊗V⊗V⊗V*⊗V* (n = 5, nLow = 3), Casimir 71/8, K-type multiplicity two. -/
def r3V₁ : Sparse :=
  [(65, (2 : ℤ)), (68, (2 : ℤ)), (80, (-4 : ℤ)), (130, (-1 : ℤ)), (136, (-1 : ℤ)), (160, (2 : ℤ)), (195, (-1 : ℤ)), (204, (-1 : ℤ)), (240, (2 : ℤ)), (257, (-2 : ℤ)), (260, (-2 : ℤ)), (272, (4 : ℤ)), (390, (1 : ℤ)), (393, (1 : ℤ)), (402, (-2 : ℤ)), (408, (-2 : ℤ)), (417, (1 : ℤ)), (420, (1 : ℤ)), (455, (1 : ℤ)), (461, (1 : ℤ)), (467, (-2 : ℤ)), (476, (-2 : ℤ)), (497, (1 : ℤ)), (500, (1 : ℤ)), (514, (1 : ℤ)), (520, (1 : ℤ)), (544, (-2 : ℤ)), (582, (-1 : ℤ)), (585, (-1 : ℤ)), (594, (2 : ℤ)), (600, (2 : ℤ)), (609, (-1 : ℤ)), (612, (-1 : ℤ)), (739, (3 : ℤ)), (748, (3 : ℤ)), (754, (-3 : ℤ)), (760, (-3 : ℤ)), (771, (1 : ℤ)), (780, (1 : ℤ)), (816, (-2 : ℤ)), (839, (-1 : ℤ)), (845, (-1 : ℤ)), (851, (2 : ℤ)), (860, (2 : ℤ)), (881, (-1 : ℤ)), (884, (-1 : ℤ)), (931, (-3 : ℤ)), (940, (-3 : ℤ)), (946, (3 : ℤ)), (952, (3 : ℤ))]

/-- Explicit V-type vector, R₃ = (1,2,0) in V⊗V⊗V⊗V*⊗V* (n = 5, nLow = 3), Casimir 71/8, K-type multiplicity two. -/
def r3V₂ : Sparse :=
  [(65, (2 : ℤ)), (80, (-2 : ℤ)), (130, (-1 : ℤ)), (160, (1 : ℤ)), (195, (-1 : ℤ)), (240, (1 : ℤ)), (257, (-2 : ℤ)), (272, (2 : ℤ)), (393, (1 : ℤ)), (402, (-1 : ℤ)), (408, (-1 : ℤ)), (417, (1 : ℤ)), (461, (1 : ℤ)), (467, (-1 : ℤ)), (476, (-1 : ℤ)), (497, (1 : ℤ)), (514, (1 : ℤ)), (544, (-1 : ℤ)), (585, (-1 : ℤ)), (594, (1 : ℤ)), (600, (1 : ℤ)), (609, (-1 : ℤ)), (715, (1 : ℤ)), (718, (-1 : ℤ)), (739, (2 : ℤ)), (748, (1 : ℤ)), (754, (-2 : ℤ)), (760, (-1 : ℤ)), (771, (1 : ℤ)), (816, (-1 : ℤ)), (845, (-1 : ℤ)), (851, (1 : ℤ)), (860, (1 : ℤ)), (881, (-1 : ℤ)), (907, (-1 : ℤ)), (910, (1 : ℤ)), (931, (-2 : ℤ)), (940, (-1 : ℤ)), (946, (2 : ℤ)), (952, (1 : ℤ))]

/-- Explicit Q-type vector (scaled by 2 to clear denominators), R₃ = (1,2,0) in V⊗V⊗V⊗V*⊗V* (n = 5, nLow = 3), Casimir 71/8, K-type multiplicity two. -/
def r3Q₁ : Sparse :=
  [(70, (2 : ℤ)), (73, (1 : ℤ)), (82, (-2 : ℤ)), (88, (-1 : ℤ)), (97, (-1 : ℤ)), (100, (1 : ℤ)), (138, (-1 : ℤ)), (162, (1 : ℤ)), (206, (-1 : ℤ)), (236, (-1 : ℤ)), (242, (1 : ℤ)), (248, (1 : ℤ)), (262, (-2 : ℤ)), (265, (-1 : ℤ)), (274, (2 : ℤ)), (280, (1 : ℤ)), (289, (1 : ℤ)), (292, (-1 : ℤ)), (410, (-1 : ℤ)), (422, (1 : ℤ)), (478, (-1 : ℤ)), (493, (-1 : ℤ)), (502, (1 : ℤ)), (505, (1 : ℤ)), (522, (1 : ℤ)), (546, (-1 : ℤ)), (602, (1 : ℤ)), (614, (-1 : ℤ)), (750, (2 : ℤ)), (762, (-2 : ℤ)), (782, (1 : ℤ)), (812, (1 : ℤ)), (818, (-1 : ℤ)), (824, (-1 : ℤ)), (862, (1 : ℤ)), (877, (1 : ℤ)), (886, (-1 : ℤ)), (889, (-1 : ℤ)), (942, (-2 : ℤ)), (954, (2 : ℤ))]

/-- Explicit Q-type vector (scaled by 2 to clear denominators), R₃ = (1,2,0) in V⊗V⊗V⊗V*⊗V* (n = 5, nLow = 3), Casimir 71/8, K-type multiplicity two. -/
def r3Q₂ : Sparse :=
  [(70, (1 : ℤ)), (73, (2 : ℤ)), (82, (-1 : ℤ)), (88, (-2 : ℤ)), (97, (1 : ℤ)), (100, (-1 : ℤ)), (138, (-1 : ℤ)), (168, (1 : ℤ)), (203, (-1 : ℤ)), (227, (-1 : ℤ)), (242, (1 : ℤ)), (248, (1 : ℤ)), (262, (-1 : ℤ)), (265, (-2 : ℤ)), (274, (1 : ℤ)), (280, (2 : ℤ)), (289, (-1 : ℤ)), (292, (1 : ℤ)), (410, (-1 : ℤ)), (425, (1 : ℤ)), (475, (-1 : ℤ)), (487, (-1 : ℤ)), (502, (1 : ℤ)), (505, (1 : ℤ)), (522, (1 : ℤ)), (552, (-1 : ℤ)), (602, (1 : ℤ)), (617, (-1 : ℤ)), (747, (2 : ℤ)), (762, (-2 : ℤ)), (779, (1 : ℤ)), (803, (1 : ℤ)), (818, (-1 : ℤ)), (824, (-1 : ℤ)), (859, (1 : ℤ)), (871, (1 : ℤ)), (886, (-1 : ℤ)), (889, (-1 : ℤ)), (939, (-2 : ℤ)), (954, (2 : ℤ))]

/-- R₀ = (1,0,0) in V (n = 1, nLow = 1), Casimir 15/8: both vectors are `8C₂` eigenvectors at `15`,
    twice-K-type-Casimir eigenvectors `(3, 0)` and `(0, 3)`, supported on the
    V/Q weights, with the stated norms and `E₀₂` coupling. -/
theorem r0_exact :
    casimir8 1 1 r0V = normalize (scale (15) r0V) ∧
    casimir8 1 1 r0Q = normalize (scale (15) r0Q) ∧
    kCasimir2 1 1 0 1 r0V = normalize (scale 3 r0V) ∧
    kCasimir2 1 1 2 3 r0V = [] ∧
    kCasimir2 1 1 0 1 r0Q = [] ∧
    kCasimir2 1 1 2 3 r0Q = normalize (scale 3 r0Q) ∧
    supportedOnWeight 1 1 [3, -1, -1, -1] r0V = true ∧
    supportedOnWeight 1 1 [-1, -1, 3, -1] r0Q = true ∧
    normSq r0V = 1 ∧ normSq r0Q = 1 ∧
    coupling 1 1 r0V r0Q = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- R₁ = (0,1,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 39/8: both vectors are `8C₂` eigenvectors at `39`,
    twice-K-type-Casimir eigenvectors `(3, 0)` and `(0, 3)`, supported on the
    V/Q weights, with the stated norms and `E₀₂` coupling. -/
theorem r1_exact :
    casimir8 3 2 r1V = normalize (scale (39) r1V) ∧
    casimir8 3 2 r1Q = normalize (scale (39) r1Q) ∧
    kCasimir2 3 2 0 1 r1V = normalize (scale 3 r1V) ∧
    kCasimir2 3 2 2 3 r1V = [] ∧
    kCasimir2 3 2 0 1 r1Q = [] ∧
    kCasimir2 3 2 2 3 r1Q = normalize (scale 3 r1Q) ∧
    supportedOnWeight 3 2 [3, -1, -1, -1] r1V = true ∧
    supportedOnWeight 3 2 [-1, -1, 3, -1] r1Q = true ∧
    normSq r1V = 12 ∧ normSq r1Q = 12 ∧
    coupling 3 2 r1V r1Q = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- R₂ = (2,0,1) in V⊗V⊗V* (n = 3, nLow = 2), Casimir 55/8: both vectors are `8C₂` eigenvectors at `55`,
    twice-K-type-Casimir eigenvectors `(3, 0)` and `(0, 3)`, supported on the
    V/Q weights, with the stated norms and `E₀₂` coupling. -/
theorem r2_exact :
    casimir8 3 2 r2V = normalize (scale (55) r2V) ∧
    casimir8 3 2 r2Q = normalize (scale (55) r2Q) ∧
    kCasimir2 3 2 0 1 r2V = normalize (scale 3 r2V) ∧
    kCasimir2 3 2 2 3 r2V = [] ∧
    kCasimir2 3 2 0 1 r2Q = [] ∧
    kCasimir2 3 2 2 3 r2Q = normalize (scale 3 r2Q) ∧
    supportedOnWeight 3 2 [3, -1, -1, -1] r2V = true ∧
    supportedOnWeight 3 2 [-1, -1, 3, -1] r2Q = true ∧
    normSq r2V = 60 ∧ normSq r2Q = 60 ∧
    coupling 3 2 r2V r2Q = 90 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- R₃ = (1,2,0): both exhibited V vectors and both exhibited Q vectors
    are `8C₂` eigenvectors at `71` with twice-K-type-Casimir
    eigenvalues `(3, 0)` and `(0, 3)` on the V/Q weights. -/
theorem r3_eigenvectors :
    casimir8 5 3 r3V₁ = normalize (scale 71 r3V₁) ∧
    casimir8 5 3 r3V₂ = normalize (scale 71 r3V₂) ∧
    casimir8 5 3 r3Q₁ = normalize (scale 71 r3Q₁) ∧
    casimir8 5 3 r3Q₂ = normalize (scale 71 r3Q₂) ∧
    kCasimir2 5 3 0 1 r3V₁ = normalize (scale 3 r3V₁) ∧
    kCasimir2 5 3 0 1 r3V₂ = normalize (scale 3 r3V₂) ∧
    kCasimir2 5 3 2 3 r3V₁ = [] ∧ kCasimir2 5 3 2 3 r3V₂ = [] ∧
    kCasimir2 5 3 0 1 r3Q₁ = [] ∧ kCasimir2 5 3 0 1 r3Q₂ = [] ∧
    kCasimir2 5 3 2 3 r3Q₁ = normalize (scale 3 r3Q₁) ∧
    kCasimir2 5 3 2 3 r3Q₂ = normalize (scale 3 r3Q₂) ∧
    supportedOnWeight 5 3 [3, -1, -1, -1] r3V₁ = true ∧
    supportedOnWeight 5 3 [3, -1, -1, -1] r3V₂ = true ∧
    supportedOnWeight 5 3 [-1, -1, 3, -1] r3Q₁ = true ∧
    supportedOnWeight 5 3 [-1, -1, 3, -1] r3Q₂ = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- R₃ Gram matrices and coupling matrix, entry by entry:
    `G_V = [[192, 96], [96, 64]]`, `G_Q = [[64, 32], [32, 64]]`
    (Q vectors scaled by 2), `Y = [[144, 144], [48, 96]]`. -/
theorem r3_gram_and_coupling :
    dot r3V₁ r3V₁ = 192 ∧ dot r3V₁ r3V₂ = 96 ∧ dot r3V₂ r3V₂ = 64 ∧
    dot r3Q₁ r3Q₁ = 64 ∧ dot r3Q₁ r3Q₂ = 32 ∧ dot r3Q₂ r3Q₂ = 64 ∧
    coupling 5 3 r3V₁ r3Q₁ = 144 ∧ coupling 5 3 r3V₁ r3Q₂ = 144 ∧
    coupling 5 3 r3V₂ r3Q₁ = 48 ∧ coupling 5 3 r3V₂ r3Q₂ = 96 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Both R₃ singular values are exactly `3/2`.** With the Q vectors
    scaled by 2, `G_Q = [[64, 32], [32, 64]]` and
    `96 G_Q⁻¹ = [[2, -1], [-1, 2]]`. The identity
    `Y (96 G_Q⁻¹) Yᵀ = 216 G_V`, i.e. `Y G_Q⁻¹ Yᵀ = (9/4) G_V`, says the
    coupling operator between the exhibited two-dimensional V and Q
    spans, measured in their own inner products, is `3/2` times an
    isometry: both singular values equal `3/2`, with no hierarchy
    between them. -/
theorem r3_singular_values :
    (144 : ℤ) * 2 * 144 + 144 * (-1) * 144 +
      144 * (-1) * 144 + 144 * 2 * 144 = 216 * 192 ∧
    (144 : ℤ) * 2 * 48 + 144 * (-1) * 96 +
      144 * (-1) * 48 + 144 * 2 * 96 = 216 * 96 ∧
    (48 : ℤ) * 2 * 48 + 48 * (-1) * 96 +
      96 * (-1) * 48 + 96 * 2 * 96 = 216 * 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The exact diagonal Yukawa couplings on round Gr(2,4) are
    `1, 1/2, 3/2, 3/2`.** For the single-vector sectors the normalized
    coupling squared `⟨V|E₀₂|Q⟩² / (‖V‖²‖Q‖²)` is `1, 1/4, 9/4` with
    positive unnormalized coupling, so the normalized couplings are
    `1, 1/2, 3/2`; for R₃ both singular values are `3/2` by
    `r3_singular_values`. Largest over smallest is exactly `3`: on the
    round Grassmannian there is no large hierarchy. -/
theorem yukawa_values :
    (coupling 1 1 r0V r0Q : ℚ) ^ 2 / (normSq r0V * normSq r0Q) = 1 ∧
    (coupling 3 2 r1V r1Q : ℚ) ^ 2 / (normSq r1V * normSq r1Q) = (1 / 2) ^ 2 ∧
    (coupling 3 2 r2V r2Q : ℚ) ^ 2 / (normSq r2V * normSq r2Q) = (3 / 2) ^ 2 ∧
    (0 : ℤ) < coupling 1 1 r0V r0Q ∧
    (0 : ℤ) < coupling 3 2 r1V r1Q ∧
    (0 : ℤ) < coupling 3 2 r2V r2Q ∧
    (3 / 2 : ℚ) / (1 / 2) = 3 := by
  have h0 := r0_exact
  have h1 := r1_exact
  have h2 := r2_exact
  rw [h0.2.2.2.2.2.2.2.2.2.2, h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1]
  norm_num

#print axioms r0_exact
#print axioms r1_exact
#print axioms r2_exact
#print axioms r3_eigenvectors
#print axioms r3_gram_and_coupling
#print axioms r3_singular_values
#print axioms yukawa_values

end GppExactYukawa
