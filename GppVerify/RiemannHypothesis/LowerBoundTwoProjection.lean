import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The two-projection (Hankel) identities (lower-bound Piece 2)

Source: Heart of the Cosmos (seat D5), Lean-ready blueprint of 2026-12-11,
Piece 2 (from GPPDiscovery5 run 4 §9 item 2; Hardy pair `K = H²₊`,
`L = U⁻¹H²₋`, Hankel operator `H = (1 - P) U P`).

Pure algebra in a star ring `A` (e.g. `H →L[ℂ] H` for a Hilbert space `H`,
with `star` the adjoint): `P` a star projection, `U` an isometry
(`star U * U = 1`). With `P̂ = star U * (1 - P) * U` the pulled-back
complementary projection, `H = (1 - P) * U * P` the Hankel block and
`T = P * U * P` the Toeplitz block:

* (a) `P * P̂ * P = star H * H`,
* (b) `P * (1 - P̂) * P = star T * T`,
* (c) `star T * T + star H * H = P`,
* (d) `1 - P - P̂ = star U * P * U - P`.

If moreover `U * star U = 1` then (e) `P̂` is a star projection; the
companion identity `1 - P̂ = star U * P * U` in fact needs only
`star U * U = 1`. Finally (f) `2 - P - P̂` is a sum of two star squares,
hence `0 ≤ 2 - P - P̂` in a star-ordered ring (the "pair operator ≥ 0");
this also needs only `star U * U = 1`.

**Scope.** These are exact algebraic identities about two projections and
an isometry. They say nothing about any specific operator, the Weil form,
or RH.
-/

open scoped InnerProductSpace

namespace GppLowerBoundTwoProjection

variable {A : Type*} [Ring A] [StarRing A] {P U : A}

/-- The pulled-back complementary projection `P̂ = star U * (1 - P) * U`. -/
def hatP (P U : A) : A := star U * (1 - P) * U

/-- The Hankel block `H = (1 - P) * U * P`. -/
def hankel (P U : A) : A := (1 - P) * U * P

/-- The Toeplitz block `T = P * U * P`. -/
def toeplitz (P U : A) : A := P * U * P

/-- `1 - P̂ = star U * P * U`: the complement of the pulled-back projection
is the pulled-back projection itself. Needs only `star U * U = 1`. -/
theorem one_sub_hatP (hU : star U * U = 1) :
    1 - hatP P U = star U * P * U := by
  have h : hatP P U = 1 - star U * P * U := by
    simp [hatP, mul_sub, sub_mul, mul_assoc, hU]
  rw [h]
  simp

/-- **Piece 2(a).** `P * P̂ * P = star H * H`: the compression of the
pulled-back complementary projection to `ran P` is the Hankel Gram form. -/
theorem mul_hatP_mul (hP : IsStarProjection P) :
    P * hatP P U * P = star (hankel P U) * hankel P U := by
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQs : star (1 - P) = 1 - P := by simp [hPs]
  have hQQ : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have hQ : ∀ x : A, (1 - P) * ((1 - P) * x) = (1 - P) * x := fun x => by
    rw [← mul_assoc, hQQ]
  simp only [hatP, hankel, star_mul, hPs, hQs, mul_assoc, hQ]

/-- **Piece 2(b).** `P * (1 - P̂) * P = star T * T`: the compression of
`1 - P̂` to `ran P` is the Toeplitz Gram form. -/
theorem mul_one_sub_hatP_mul (hP : IsStarProjection P) (hU : star U * U = 1) :
    P * (1 - hatP P U) * P = star (toeplitz P U) * toeplitz P U := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hP' : ∀ x : A, P * (P * x) = P * x := fun x => by
    rw [← mul_assoc, hPP]
  rw [one_sub_hatP hU]
  simp only [toeplitz, star_mul, hPs, mul_assoc, hP']

/-- **Piece 2(c).** `star T * T + star H * H = P`: the Toeplitz and Hankel
Gram forms partition the projection `P` (squared singular values sum to 1
on `ran P`). -/
theorem star_toeplitz_mul_add_star_hankel_mul
    (hP : IsStarProjection P) (hU : star U * U = 1) :
    star (toeplitz P U) * toeplitz P U + star (hankel P U) * hankel P U = P := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  rw [← mul_one_sub_hatP_mul hP hU, ← mul_hatP_mul hP]
  have h : P * (1 - hatP P U) * P + P * hatP P U * P
      = P * ((1 - hatP P U) + hatP P U) * P := by noncomm_ring
  rw [h]
  simp [hPP]

/-- **Piece 2(d).** `1 - P - P̂ = star U * P * U - P`. -/
theorem one_sub_sub_hatP (hU : star U * U = 1) :
    1 - P - hatP P U = star U * P * U - P := by
  have h := one_sub_hatP (P := P) (U := U) hU
  have h' : 1 - P - hatP P U = (1 - hatP P U) - P := by noncomm_ring
  rw [h', h]

/-- **Piece 2(e).** If `U * star U = 1` then `P̂` is a star projection.
(Only this half of unitarity is needed here; `1 - P̂ = star U * P * U`
is `one_sub_hatP`, which needs only `star U * U = 1`.) -/
theorem isStarProjection_hatP (hP : IsStarProjection P) (hU' : U * star U = 1) :
    IsStarProjection (hatP P U) := by
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQs : star (1 - P) = 1 - P := by simp [hPs]
  have hQQ : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  constructor
  · -- idempotent: the middle `U * star U` collapses to `1`
    show hatP P U * hatP P U = hatP P U
    have hmid : ∀ x : A, U * (star U * x) = x := fun x => by
      rw [← mul_assoc, hU', one_mul]
    have hQ : ∀ x : A, (1 - P) * ((1 - P) * x) = (1 - P) * x := fun x => by
      rw [← mul_assoc, hQQ]
    simp only [hatP, mul_assoc, hmid, hQ]
  · -- self-adjoint
    show star (hatP P U) = hatP P U
    simp only [hatP, star_mul, star_star, hQs, mul_assoc]

/-- **Piece 2(f), decomposition.** `2 - P - P̂` is a sum of two star
squares: `star (1 - P) * (1 - P) + star (P * U) * (P * U)`. Needs only
`star U * U = 1`. -/
theorem two_sub_sub_hatP_eq (hP : IsStarProjection P) (hU : star U * U = 1) :
    2 - P - hatP P U
      = star (1 - P) * (1 - P) + star (P * U) * (P * U) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQs : star (1 - P) = 1 - P := by simp [hPs]
  have hQQ : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have h1 : star (1 - P) * (1 - P) = 1 - P := by rw [hQs, hQQ]
  have h2 : star (P * U) * (P * U) = star U * P * U := by
    have hP' : ∀ x : A, P * (P * x) = P * x := fun x => by
      rw [← mul_assoc, hPP]
    simp only [star_mul, hPs, mul_assoc, hP']
  rw [h1, h2, ← one_sub_hatP hU]
  have htwo : (2 : A) = 1 + 1 := by norm_num
  rw [htwo]
  noncomm_ring

/-- **Piece 2(f).** In a star-ordered ring, `0 ≤ 2 - P - P̂` (the pair
operator is nonnegative), by the star-square decomposition
`two_sub_sub_hatP_eq`. Needs only `star U * U = 1`. -/
theorem two_sub_sub_hatP_nonneg [PartialOrder A] [StarOrderedRing A]
    (hP : IsStarProjection P) (hU : star U * U = 1) :
    0 ≤ 2 - P - hatP P U := by
  rw [two_sub_sub_hatP_eq hP hU]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

/-- **Hilbert-space corollary of Piece 2(c).** For operators on a Hilbert
space, `‖T x‖² + ‖H x‖² = ‖P x‖²` for every `x`: the Toeplitz and Hankel
blocks split the energy of `P x` (squared singular values sum to 1 on
`ran P`). -/
theorem norm_toeplitz_sq_add_norm_hankel_sq
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {P U : H →L[𝕜] H}
    (hP : IsStarProjection P) (hU : star U * U = 1) (x : H) :
    ‖toeplitz P U x‖ ^ 2 + ‖hankel P U x‖ ^ 2 = ‖P x‖ ^ 2 := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hT : ⟪x, (star (toeplitz P U) * toeplitz P U) x⟫_𝕜
      = ⟪toeplitz P U x, toeplitz P U x⟫_𝕜 := by
    simp [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hH : ⟪x, (star (hankel P U) * hankel P U) x⟫_𝕜
      = ⟪hankel P U x, hankel P U x⟫_𝕜 := by
    simp [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hPx : ⟪x, P x⟫_𝕜 = ⟪P x, P x⟫_𝕜 := by
    calc ⟪x, P x⟫_𝕜 = ⟪x, (star P * P) x⟫_𝕜 := by rw [hPs, hPP]
      _ = ⟪P x, P x⟫_𝕜 := by
          simp [ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
  have hsum : ⟪toeplitz P U x, toeplitz P U x⟫_𝕜
      + ⟪hankel P U x, hankel P U x⟫_𝕜 = ⟪P x, P x⟫_𝕜 := by
    have h := congrArg (fun S : H →L[𝕜] H => ⟪x, S x⟫_𝕜)
      (star_toeplitz_mul_add_star_hankel_mul hP hU)
    simp only [add_apply, inner_add_right] at h
    rw [hT, hH, hPx] at h
    exact h
  have hre := congrArg (fun z : 𝕜 => RCLike.re z) hsum
  simpa [map_add, inner_self_eq_norm_sq] using hre

#print axioms one_sub_hatP
#print axioms mul_hatP_mul
#print axioms mul_one_sub_hatP_mul
#print axioms star_toeplitz_mul_add_star_hankel_mul
#print axioms one_sub_sub_hatP
#print axioms isStarProjection_hatP
#print axioms two_sub_sub_hatP_eq
#print axioms two_sub_sub_hatP_nonneg
#print axioms norm_toeplitz_sq_add_norm_hankel_sq

end GppLowerBoundTwoProjection
