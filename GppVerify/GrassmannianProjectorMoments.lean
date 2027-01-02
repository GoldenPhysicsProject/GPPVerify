import Mathlib.Tactic

/-!
# Gr(2,4) projector moments: E[P] = (1/2) I, chordal expectation, Plücker norm
# Lean 4 | GPPVerify
# Author: Daniel Toupin | Golden Physics Project

## Statement

A point of the real Grassmannian Gr(2,4) is a rank-two orthogonal projector
`P` on `ℝ⁴`, equivalently `P = u uᵀ + v vᵀ` for an orthonormal basis `u, v`
of the plane.  Under the rotation-invariant (Haar) distribution on Gr(2,4)
the expected projector is

  `E[P] = (1/2) I`,

because the expectation is invariant under conjugation, hence a scalar
matrix, and its trace is the rank, `2 = 4 · (1/2)`.  In fact the finite
subgroup of signed permutations already forces this: permutation invariance
equalizes the diagonal, sign flips kill the off-diagonal, and the trace
fixes the diagonal value.  That finite-symmetry argument is what is proved
here, with the expectation matrix `E` as the object and invariance as the
named hypothesis -- the Haar integral itself is not constructed.

Consequences proved below:

* `E[P] = (1/2) I` from signed-permutation invariance and trace `2`.
* Chordal expectation: for a fixed rank-two projector `Q`,
  `E[ (1/2) ‖P - Q‖_F² ] = 1`, via `E[⟨P, Q⟩] = ⟨E[P], Q⟩ = 1` and the
  pointwise Frobenius expansion.  Linearity of expectation is the named
  input identifying the two sides.
* Plücker coordinates `p_ij = u_i v_j - u_j v_i` satisfy the Lagrange
  identity `∑_{i<j} p_ij² = ‖u‖²‖v‖² - ⟨u,v⟩²`, hence `= 1` for an
  orthonormal pair; by the transitive `S₄` action on the six coordinates,
  equal coordinate expectations summing to `1` are each `1/6`.

Exact scope: these are the finite-dimensional moment identities.  No Haar
measure on Gr(2,4) is constructed here, and no statement about zeros,
masses, or dynamics is made.
-/

namespace GppGr24ProjectorMoments

open Matrix Finset

/-- The rank-two projector onto the span of `u` and `v`, as a real matrix. -/
def projectorOf (u v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => u i * u j + v i * v j

/-- Frobenius inner product of two real `4 × 4` matrices. -/
def frobInner (A B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Plücker coordinate `p_ij = u_i v_j - u_j v_i`. -/
def plucker (u v : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  u i * v j - u j * v i

/-- Sum of squares of the six Plücker coordinates. -/
def pluckerSq (u v : Fin 4 → ℝ) : ℝ :=
  plucker u v 0 1 ^ 2 + plucker u v 0 2 ^ 2 + plucker u v 0 3 ^ 2
    + plucker u v 1 2 ^ 2 + plucker u v 1 3 ^ 2 + plucker u v 2 3 ^ 2

/-- The projector of an orthonormal pair has trace `2`, its rank. -/
theorem trace_projectorOf (u v : Fin 4 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    (projectorOf u v).trace = 2 := by
  have h : (projectorOf u v).trace
      = (∑ i, u i ^ 2) + (∑ i, v i ^ 2) := by
    simp [projectorOf, Matrix.trace, Matrix.diag, Finset.sum_add_distrib, sq]
  rw [h, hu, hv]
  norm_num

/-- The projector of an orthonormal pair is idempotent: `P * P = P`. -/
theorem projectorOf_mul_self (u v : Fin 4 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (huv : ∑ i, u i * v i = 0) :
    projectorOf u v * projectorOf u v = projectorOf u v := by
  have hu4 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four] using hu
  have hv4 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four] using hv
  have huv4 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
    simpa [Fin.sum_univ_four] using huv
  have hvu4 : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3 = 0 := by
    have h := huv4
    linear_combination h
  ext i j
  simp only [projectorOf, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
  linear_combination
    (u i * u j) * hu4 + (u i * v j) * huv4 + (v i * u j) * hvu4
      + (v i * v j) * hv4

/-- A `4 × 4` matrix with equal diagonal entries, zero off-diagonal entries,
and trace `2` is `(1/2) I`.  This is the linear-algebra core of
`E[P] = (1/2) I` for a rank-two projector on `ℝ⁴`. -/
theorem eq_half_one_of_diag_offdiag_trace (E : Matrix (Fin 4) (Fin 4) ℝ)
    (hdiag : ∀ i j, E i i = E j j)
    (hoff : ∀ i j, i ≠ j → E i j = 0)
    (htrace : E.trace = 2) :
    E = (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h00 : E 0 0 = 1 / 2 := by
    have h := htrace
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h
    rw [hdiag 1 0, hdiag 2 0, hdiag 3 0] at h
    linarith
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hdiag i 0, h00]
    simp
  · rw [hoff i j hij]
    simp [Matrix.one_apply_ne hij]

/-- Signed-permutation invariance forces the expectation: if `E` is invariant
under simultaneous permutation of indices, odd under sign flips off the
diagonal, and has trace `2`, then `E = (1/2) I`.  The Haar expectation of a
rank-two projector on Gr(2,4) satisfies these hypotheses; the finite signed
permutation subgroup already determines the first moment. -/
theorem expectation_eq_half_one (E : Matrix (Fin 4) (Fin 4) ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (i j : Fin 4), E (σ i) (σ j) = E i j)
    (hsign : ∀ i j : Fin 4, i ≠ j → E i j = -E i j)
    (htrace : E.trace = 2) :
    E = (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  apply eq_half_one_of_diag_offdiag_trace E _ _ htrace
  · intro i j
    have h := hperm (Equiv.swap i j) i i
    rw [Equiv.swap_apply_left] at h
    exact h.symm
  · intro i j hij
    have h := hsign i j hij
    linarith

/-- The expected Frobenius inner product with a fixed rank-two projector `Q`
is `1`: `⟨E[P], Q⟩ = ⟨(1/2) I, Q⟩ = (1/2) tr Q = 1`. -/
theorem frobInner_expectation (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q.trace = 2) :
    frobInner ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) Q = 1 := by
  have hrow : ∀ i : Fin 4,
      (∑ j, ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j * Q i j)
        = (1 / 2) * Q i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [Matrix.one_apply_ne (fun h : i = j => hij h.symm)]
    · simp
  have h : frobInner ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) Q
      = (1 / 2) * Q.trace := by
    simp only [frobInner, hrow]
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  rw [h, hQ]
  norm_num

/-- Pointwise Frobenius expansion of the squared chordal numerator. -/
theorem frob_sq_sub (P Q : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i, ∑ j, (P i j - Q i j) ^ 2)
      = frobInner P P + frobInner Q Q - 2 * frobInner P Q := by
  have h : ∀ i j : Fin 4, (P i j - Q i j) ^ 2
      = P i j * P i j + Q i j * Q i j - 2 * (P i j * Q i j) :=
    fun i j => by ring
  simp_rw [h]
  simp [frobInner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Chordal expectation: with `‖P‖_F² = ‖Q‖_F² = 2` (rank two) and expected
inner product `E[⟨P, Q⟩] = 1`, the expected squared chordal distance
`(1/2) ‖P - Q‖_F²` equals `1`.  Linearity of expectation is the input that
identifies `E[⟨P, Q⟩]` with `⟨E[P], Q⟩ = 1` above. -/
theorem chordal_expectation (hPP hQQ hPQ : ℝ)
    (h1 : hPP = 2) (h2 : hQQ = 2) (h3 : hPQ = 1) :
    (1 / 2) * (hPP + hQQ - 2 * hPQ) = 1 := by
  rw [h1, h2, h3]
  norm_num

/-- Lagrange identity: the squared Plücker norm is
`‖u‖²‖v‖² - ⟨u, v⟩²`. -/
theorem pluckerSq_eq (u v : Fin 4 → ℝ) :
    pluckerSq u v
      = (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 := by
  simp only [pluckerSq, plucker, Fin.sum_univ_four]
  ring

/-- For an orthonormal pair the Plücker vector is a unit vector in `ℝ⁶`:
the six squared Plücker coordinates sum to `1`. -/
theorem pluckerSq_orthonormal (u v : Fin 4 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (huv : ∑ i, u i * v i = 0) :
    pluckerSq u v = 1 := by
  rw [pluckerSq_eq, hu, hv, huv]
  norm_num

/-- Equal coordinate expectations summing to `1` are each `1/6`: the
expected squared Plücker coordinate under the invariant distribution on
Gr(2,4), by transitivity of `S₄` on the six coordinates. -/
theorem plucker_expectation (e : Fin 6 → ℝ)
    (heq : ∀ i j, e i = e j) (hsum : ∑ i, e i = 1) :
    ∀ i, e i = 1 / 6 := by
  have h0 : e 0 = 1 / 6 := by
    have h := hsum
    simp only [Fin.sum_univ_six] at h
    rw [heq 1 0, heq 2 0, heq 3 0, heq 4 0, heq 5 0] at h
    linarith
  intro i
  rw [heq i 0, h0]

#print axioms trace_projectorOf
#print axioms projectorOf_mul_self
#print axioms eq_half_one_of_diag_offdiag_trace
#print axioms expectation_eq_half_one
#print axioms frobInner_expectation
#print axioms frob_sq_sub
#print axioms chordal_expectation
#print axioms pluckerSq_eq
#print axioms pluckerSq_orthonormal
#print axioms plucker_expectation

end GppGr24ProjectorMoments
