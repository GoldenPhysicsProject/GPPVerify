import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gleason's theorem: precise statement, proved converse, proved uniqueness

This module replaces the `open_gleason_uniqueness : True` stub formerly in
`QuantumGravity/BornRuleHaar.lean`.  It does **not** prove Gleason's theorem
(1957).  What it does, exactly:

1. It states the finite-dimensional theorem precisely as
   `GleasonStatement`: on a complex inner product space of dimension
   `≥ 3`, every frame function (nonnegative, summing to `1` over every
   orthonormal basis) is `x ↦ re ⟪x, T x⟫` on unit vectors for a density
   operator `T` (positive, trace `1`).  The dimension hypothesis is
   essential — the statement is false in dimension 2 — and the earlier
   stub's phrasing ("unique probability measure on projective Hilbert
   space invariant under `U(H)`") was not Gleason's theorem; this is.
2. It proves the converse direction in full: every density operator
   defines a frame function (`densityOperator_isFrameFunction`), via
   `∑ i, ⟪b i, T (b i)⟫ = trace T` over any orthonormal basis.
3. It proves uniqueness of the density operator
   (`densityOperator_unique`): two positive operators agreeing on all
   unit vectors are equal, by scaling and polarization
   (`LinearMap.IsSymmetric.inner_map_self_eq_zero`).

The remaining obligation is Gleason's theorem itself — a known theorem to
formalize (the hard direction, frame function ⟹ density operator), not an
named target.  The infinite-dimensional version additionally needs
trace-class operators, which Mathlib does not have; the finite-dimensional
statement here is the one the Born-rule application uses.
-/

open scoped InnerProductSpace

namespace GppGleason

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- A frame function on `H`: a nonnegative function summing to `1` over
    every orthonormal basis.  (Gleason's original definition asks this
    only on unit vectors; the values off the unit sphere are irrelevant
    here because orthonormal basis vectors are unit, and the density
    operator formula extends to all vectors anyway.) -/
def IsFrameFunction (f : H → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H), ∑ i, f (b i) = 1

/-- A density operator on `H`: positive (symmetric with
    `0 ≤ re ⟪T x, x⟫` for all `x`, in Mathlib's `LinearMap.IsPositive`)
    and of trace `1`. -/
def IsDensityOperator (T : H →ₗ[ℂ] H) : Prop :=
  T.IsPositive ∧ LinearMap.trace ℂ H T = 1

/-- **Gleason's theorem (1957), finite-dimensional form, stated precisely.**

    This is a definition of the obligation, not a proof of it. -/
def GleasonStatement (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : Prop :=
  3 ≤ Module.finrank ℂ H →
  ∀ f : H → ℝ, IsFrameFunction f →
    ∃ T : H →ₗ[ℂ] H, IsDensityOperator T ∧
      ∀ x : H, ‖x‖ = 1 → f x = (⟪x, T x⟫_ℂ).re

/-- The diagonal of an operator in an orthonormal basis sums to its trace:
    `∑ i, ⟪b i, T (b i)⟫ = trace T`. -/
theorem sum_inner_apply_eq_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (T : H →ₗ[ℂ] H) :
    ∑ i, ⟪b i, T (b i)⟫_ℂ = LinearMap.trace ℂ H T := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.repr_apply_apply]

/-- **Converse of Gleason, proved:** every density operator defines a
    frame function `x ↦ re ⟪x, T x⟫`.  Nonnegativity is positivity of
    `T`; the basis sum is the trace. -/
theorem densityOperator_isFrameFunction {T : H →ₗ[ℂ] H}
    (hT : IsDensityOperator T) :
    IsFrameFunction (fun x => (⟪x, T x⟫_ℂ).re) := by
  refine ⟨fun x => hT.1.re_inner_nonneg_right x, fun b => ?_⟩
  have hsum : ∑ i, (⟪b i, T (b i)⟫_ℂ).re
      = (∑ i, ⟪b i, T (b i)⟫_ℂ).re :=
    (map_sum (AddMonoidHom.mk' Complex.re (fun z w => Complex.add_re z w))
      (fun i => ⟪b i, T (b i)⟫_ℂ) Finset.univ).symm
  rw [hsum, sum_inner_apply_eq_trace b T, hT.2]
  simp

/-- **Uniqueness in Gleason, proved:** two positive operators whose
    quadratic forms agree on every unit vector are equal.  Scaling gives
    agreement of `re ⟪x, · x⟫` on all vectors; for the symmetric
    difference the quadratic form is real, hence zero; polarization
    (`LinearMap.IsSymmetric.inner_map_self_eq_zero`) finishes. -/
theorem densityOperator_unique {T S : H →ₗ[ℂ] H}
    (hT : T.IsPositive) (hS : S.IsPositive)
    (h : ∀ x : H, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re) :
    T = S := by
  -- Agreement on all vectors, by scaling to the unit sphere.
  have hall : ∀ x : H, (⟪x, T x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
      set c : ℝ := ‖x‖⁻¹ with hc
      have hunit : ‖(c : ℂ) • x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0:ℝ) < c), hc]
        exact inv_mul_cancel₀ (ne_of_gt hnorm)
      have hscaled := h ((c : ℂ) • x) hunit
      have hquad : ∀ A : H →ₗ[ℂ] H,
          (⟪(c : ℂ) • x, A ((c : ℂ) • x)⟫_ℂ).re = c ^ 2 * (⟪x, A x⟫_ℂ).re := by
        intro A
        have hinner : ⟪(c : ℂ) • x, A ((c : ℂ) • x)⟫_ℂ
            = ((c ^ 2 : ℝ) : ℂ) * ⟪x, A x⟫_ℂ := by
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          push_cast
          ring
        rw [hinner]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
      rw [hquad T, hquad S] at hscaled
      have hc2 : c ^ 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hc2 hscaled
  -- The difference is symmetric with vanishing real quadratic form.
  have hdiff : ∀ x : H, ⟪(T - S) x, x⟫_ℂ = 0 := by
    intro x
    have hsymm : (T - S).IsSymmetric := hT.isSymmetric.sub hS.isSymmetric
    have hreal : (⟪(T - S) x, x⟫_ℂ).im = 0 := by
      have hconj := (LinearMap.isSymmetric_iff_inner_map_self_real (T - S)).mp hsymm x
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    have hre : (⟪(T - S) x, x⟫_ℂ).re = 0 := by
      have hsub : ⟪(T - S) x, x⟫_ℂ = ⟪T x, x⟫_ℂ - ⟪S x, x⟫_ℂ := by
        simp [LinearMap.sub_apply, inner_sub_left]
      rw [hsub]
      simp only [Complex.sub_re]
      have h1 := hall x
      have h2 : (⟪T x, x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
        calc (⟪T x, x⟫_ℂ).re = ((starRingEnd ℂ) ⟪x, T x⟫_ℂ).re := by
              rw [inner_conj_symm]
          _ = (⟪x, T x⟫_ℂ).re := Complex.conj_re _
      have h3 : (⟪S x, x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re := by
        calc (⟪S x, x⟫_ℂ).re = ((starRingEnd ℂ) ⟪x, S x⟫_ℂ).re := by
              rw [inner_conj_symm]
          _ = (⟪x, S x⟫_ℂ).re := Complex.conj_re _
      rw [h2, h3, h1, sub_self]
    exact Complex.ext hre hreal
  have hzero : T - S = 0 :=
    (hT.isSymmetric.sub hS.isSymmetric).inner_map_self_eq_zero.mp hdiff
  exact sub_eq_zero.mp hzero

#print axioms densityOperator_isFrameFunction
#print axioms densityOperator_unique

end GppGleason
