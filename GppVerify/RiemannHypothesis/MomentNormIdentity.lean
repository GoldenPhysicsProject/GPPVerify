/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statement from the GPT/D2 note §4)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The moment identification `‖F‖² = λ_max(H^{1/2} M H^{1/2})` (D2 note §4, piece ii)

The rank-`k` operator of the note is `F f = ∑_j ⟨u_j, g⟩ w_j` with `g = B^{1/2} f` on the unit ball,
where `u_j = B^{-1/2} Y_j` and `w_j = C_N g_j`. Its two Gram matrices are the note's moment
matrices:

  `M = (⟨u_j, u_k⟩) = (⟨Y_j, B⁻¹ Y_k⟩)`,   `H = (⟨w_j, w_k⟩) = (⟨C_N g_j, C_N g_k⟩)`.

In matrix form (columns `u_j` of `U`, columns `w_j` of `V`) `F = V Uᵀ`, `M = Uᵀ U`, `H = Vᵀ V`.
For any symmetric `S` with `S S = H` (the positive square root `H^{1/2}`), this file proves

  `‖F‖² = ‖S M S‖`   (`opNorm_sq_eq`),

the `ℓ²` operator norms, so `‖F‖² = λ_max(H^{1/2} M H^{1/2})` as `S M S` is positive semidefinite
(`SMS_posSemidef`). The proof is the `C*`-identity: `Fᵀ F = Zᵀ Z` with `Z = S Uᵀ`, hence
`‖F‖² = ‖Z‖² = ‖Z Zᵀ‖ = ‖S M S‖`.

`exists_symm_sqrt` supplies `S = H^{1/2}` for positive semidefinite `H`. Here `λ_max` of the positive
semidefinite `S M S` is its `ℓ²` operator norm; that this norm is the largest eigenvalue is the finite-dimensional
spectral theorem and is not re-proved in this file.

This is the finite-dimensional identity for given vectors `u_j`, `w_j`; the identification of those
vectors with `B^{-1/2} Y_j` and `C_N g_j` for the concrete operators is part of the concrete-operator
pieces of Item 5. No zero of `ζ` is used.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace GppMoment

variable {d₁ d₂ k : Type*} [Fintype d₁] [Fintype d₂] [Fintype k]
  [DecidableEq d₁] [DecidableEq d₂] [DecidableEq k]

/-- The rank-`k` map `F = V Uᵀ`, `F g = ∑_j ⟨u_j, g⟩ w_j` (columns `u_j` of `U`, `w_j` of `V`). -/
def rankMap (U : Matrix d₁ k ℝ) (V : Matrix d₂ k ℝ) : Matrix d₂ d₁ ℝ := V * Uᵀ

omit [DecidableEq d₂] in
/-- **The moment identification.** If `S` is symmetric with `S S = Vᵀ V` (a square root of the Gram
matrix `H`), then `‖F‖² = ‖S (Uᵀ U) S‖` for the `ℓ²` operator norm. -/
theorem opNorm_sq_eq (U : Matrix d₁ k ℝ) (V : Matrix d₂ k ℝ) (S : Matrix k k ℝ)
    (hS : Sᵀ = S) (hSS : S * S = Vᵀ * V) :
    ‖rankMap U V‖ ^ 2 = ‖S * (Uᵀ * U) * S‖ := by
  set Z : Matrix k d₁ ℝ := S * Uᵀ with hZ
  have h1 : (rankMap U V)ᴴ * rankMap U V = Zᴴ * Z := by
    simp only [rankMap, hZ, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS]
    have e : U * Vᵀ * (V * Uᵀ) = U * (Vᵀ * V) * Uᵀ := by simp only [Matrix.mul_assoc]
    rw [e, ← hSS]
    simp only [Matrix.mul_assoc]
  have h2 : Z * Zᴴ = S * (Uᵀ * U) * S := by
    simp only [hZ, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS]
    simp only [Matrix.mul_assoc]
  have hF := Matrix.l2_opNorm_conjTranspose_mul_self (rankMap U V)
  have hZn := Matrix.l2_opNorm_conjTranspose_mul_self Zᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hZn
  rw [Matrix.l2_opNorm_conjTranspose] at hZn
  rw [h1] at hF
  have hZZ := Matrix.l2_opNorm_conjTranspose_mul_self Z
  rw [← h2]
  nlinarith [norm_nonneg (rankMap U V), norm_nonneg Z, norm_nonneg (Z * Zᴴ), norm_nonneg (Zᴴ * Z)]

omit [DecidableEq d₁] [DecidableEq d₂] [DecidableEq k] in
/-- `S M S` is positive semidefinite for symmetric `S`: it is `Z Zᵀ` with `Z = S Uᵀ`. -/
theorem SMS_posSemidef (U : Matrix d₁ k ℝ) (S : Matrix k k ℝ) (hS : Sᵀ = S) :
    (S * (Uᵀ * U) * S).PosSemidef := by
  have h : S * (Uᵀ * U) * S = (S * Uᵀ) * (S * Uᵀ)ᴴ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS]
    simp only [Matrix.mul_assoc]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

section sqrt

open scoped MatrixOrder

/-- A positive semidefinite real matrix has a symmetric (indeed positive semidefinite) square root:
`H^{1/2}` of the note. -/
theorem exists_symm_sqrt (H : Matrix k k ℝ) (hH : H.PosSemidef) :
    ∃ S : Matrix k k ℝ, Sᵀ = S ∧ S * S = H := by
  have h0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.2 hH
  refine ⟨CFC.sqrt H, ?_, CFC.sqrt_mul_sqrt_self H h0⟩
  have hsa : IsSelfAdjoint (CFC.sqrt H) := (CFC.sqrt_nonneg H).isSelfAdjoint
  have := hsa.star_eq
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this

end sqrt

end GppMoment

#print axioms GppMoment.opNorm_sq_eq
#print axioms GppMoment.SMS_posSemidef
#print axioms GppMoment.exists_symm_sqrt
