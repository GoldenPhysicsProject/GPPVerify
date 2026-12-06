import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic

open Matrix

/-!
# Full-residual Schur algebra: exact finite-dimensional identity

This module formalizes only the algebraic expansion used by the coupled
full-residual Schur argument. It does not formalize the infinite-dimensional
Weil source operator, coercivity of its high block, an interval certificate,
ARP, or RH.

For D self-adjoint with two-sided inverse E, B = D Z + R gives
  Bᵀ E B = Zᵀ D Z + Zᵀ R + Rᵀ Z + Rᵀ E R.
If Zᵀ R = 0, transposition gives Rᵀ Z = 0 and the mixed terms vanish.
-/

namespace GppFullResidualSchur

/-- Exact full-residual expansion for finite real matrices.
E is supplied with its two-sided inverse identities rather than hidden
behind a noncomputable matrix inverse. -/
theorem full_residual_expansion
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D E : Matrix m m ℝ) (B Z R : Matrix m n ℝ)
    (hD : Dᵀ = D) (hDE : D * E = 1) (hED : E * D = 1)
    (hB : B = D * Z + R) :
    Bᵀ * E * B =
      Zᵀ * D * Z + Zᵀ * R + Rᵀ * Z + Rᵀ * E * R := by
  rw [hB, Matrix.transpose_add, Matrix.transpose_mul, hD]
  simp only [Matrix.add_mul, Matrix.mul_add]
  -- Under simp's right-association the pattern `E * D` never appears syntactically in
  -- `E * (D * Z)`, so close that term with an explicit cancellation lemma.
  have hcancel : ∀ X : Matrix m n ℝ, E * (D * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hED, Matrix.one_mul]
  simp [Matrix.mul_assoc, hDE, hcancel]
  abel

/-- Galerkin orthogonality removes both mixed terms from the exact expansion.
No coercivity or positivity is asserted in this algebraic lemma. -/
theorem full_residual_expansion_of_galerkin
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D E : Matrix m m ℝ) (B Z R : Matrix m n ℝ)
    (hD : Dᵀ = D) (hDE : D * E = 1) (hED : E * D = 1)
    (hB : B = D * Z + R) (hGal : Zᵀ * R = 0) :
    Bᵀ * E * B = Zᵀ * D * Z + Rᵀ * E * R := by
  rw [full_residual_expansion D E B Z R hD hDE hED hB]
  have hRGal : Rᵀ * Z = 0 := by
    calc
      Rᵀ * Z = (Zᵀ * R)ᵀ := by simp [Matrix.transpose_mul]
      _ = 0 := by simp [hGal]
  rw [hGal, hRGal]
  simp

#print axioms GppFullResidualSchur.full_residual_expansion
#print axioms GppFullResidualSchur.full_residual_expansion_of_galerkin

end GppFullResidualSchur
