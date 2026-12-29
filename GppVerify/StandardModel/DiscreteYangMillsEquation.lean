/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.StandardModel.LatticeGaugeDynamics
import Mathlib.Tactic

/-!
# Discrete Yang–Mills equation, finite exact scope

Dynamics joint (Daniel, 2026-12-28; Turbo GO). Orientation conventions:
links `U_e` are matrices, a plaquette is the ordered product around a
4-cycle as in `LatticeGaugeDynamics`, the staple `S_e` is the sum over
plaquettes through `e` of the product of the other three links in
plaquette order, and the action summand is `Re Tr(plaquette)`.
The theorem proved is the algebraic stationarity iff for abstract
`U * S`: `Re Tr(X (U * S)) = 0` for all anti-Hermitian `X` holds iff
`U * S` is Hermitian, which is the finite Yang–Mills equation once
`S` is the staple sum. Abelian reduction: for `1 × 1` links
stationarity holds iff `z` is real, the finite
analogue whose linearization is `d*F = 0`. Continuum limit, mass
gap, Higgs potential, Yukawa values, and RG running are the next
joints. Canon point: the lattice equation is exact; the continuum
equation is a limit, and textbook variation hides boundary terms.
-/

open Matrix Finset

noncomputable section

namespace GppDiscreteYM

variable {n : ℕ}

/-- Anti-Hermitian part of a matrix. -/
def antiHermPart (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • (M - Mᴴ)

theorem antiHermPart_conjTranspose (M : Matrix (Fin n) (Fin n) ℂ) :
    (antiHermPart M)ᴴ = -antiHermPart M := by
  ext i j
  simp [antiHermPart, Matrix.conjTranspose_apply]
  ring

/-- Hermitian part of a matrix. -/
def hermPart (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • (M + Mᴴ)

theorem hermPart_conjTranspose (M : Matrix (Fin n) (Fin n) ℂ) :
    (hermPart M)ᴴ = hermPart M := by
  ext i j
  have hhalf : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    norm_num [Complex.ext_iff]
  simp only [hermPart, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, star_add, star_mul,
    RCLike.star_def, Complex.conj_conj]
  rw [hhalf]
  ring

theorem herm_add_anti (M : Matrix (Fin n) (Fin n) ℂ) :
    hermPart M + antiHermPart M = M := by
  ext i j
  simp only [hermPart, antiHermPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

/-- **Stationarity implies Hermitian.** If `Re Tr(X M) = 0` for every
anti-Hermitian `X`, then `M` is Hermitian. -/
theorem hermitian_of_stationary (M : Matrix (Fin n) (Fin n) ℂ)
    (hstat : ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X →
      (X * M).trace.re = 0) :
    Mᴴ = M := by
  set A := antiHermPart M with hA
  set H := hermPart M with hH
  have h := hstat A (antiHermPart_conjTranspose M)
  have hM : M = H + A := (herm_add_anti M).symm
  rw [hM, Matrix.mul_add, Matrix.trace_add] at h
  have hAH : (A * H).trace.re = 0 := by
    have hconj : star (A * H).trace = -(A * H).trace := by
      calc star (A * H).trace = ((A * H)ᴴ).trace := by
            rw [Matrix.trace_conjTranspose]
        _ = (Hᴴ * Aᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = (H * (-A)).trace := by
            rw [hermPart_conjTranspose, antiHermPart_conjTranspose]
        _ = -(A * H).trace := by
            rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
    have := congrArg Complex.re hconj
    simp [Complex.star_def] at this
    linarith
  have hAA : (A * A).trace.re = -∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    have hentry : ∀ i j, A j i = -starRingEnd ℂ (A i j) := by
      intro i j
      have hA' := antiHermPart_conjTranspose M
      have h2 := congrFun (congrFun hA' i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h2
      rw [← hA] at h2
      have h3 := congrArg (starRingEnd ℂ) h2
      simpa using h3
    have hterm : ∀ i j, (A i j * A j i).re = -‖A i j‖ ^ 2 := by
      intro i j
      rw [hentry i j, mul_neg, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.neg_re,
        Complex.ofReal_re]
    have hre_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
        (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih => simp [Finset.sum_insert has, Complex.add_re, ih]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [hre_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hre_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  rw [Complex.add_re, hAH, hAA] at h
  have hsum : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 0 := by linarith
  have hA0 : A = 0 := by
    ext i j
    have h1 : ∀ i ∈ Finset.univ, ∑ j, ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))).1 hsum
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ‖A i j‖)).1 (h1 i (Finset.mem_univ i)) j
      (Finset.mem_univ j)
    simp at h2
    simp [h2]
  have hMH : M = H := by rw [hM, hA0, add_zero]
  rw [hMH, hermPart_conjTranspose]

/-- **Hermitian implies stationary.** If `M` is Hermitian, then
`Re Tr(X M) = 0` for every anti-Hermitian `X`. -/
theorem stationary_of_hermitian (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : Mᴴ = M) (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    (X * M).trace.re = 0 := by
  have hconj : star (X * M).trace = -(X * M).trace := by
    calc star (X * M).trace = ((X * M)ᴴ).trace := by
          rw [Matrix.trace_conjTranspose]
      _ = (Mᴴ * Xᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (M * (-X)).trace := by rw [hM, hX]
      _ = -(X * M).trace := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  have := congrArg Complex.re hconj
  simp [Complex.star_def] at this
  linarith

/-- **Discrete Yang–Mills equation, algebraic finite form:**
anti-Hermitian stationarity for abstract `U * S` holds iff `U * S`
is Hermitian. -/
theorem discrete_yang_mills_iff (U S : Matrix (Fin n) (Fin n) ℂ) :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X →
      (X * (U * S)).trace.re = 0) ↔ (U * S)ᴴ = U * S :=
  ⟨hermitian_of_stationary (U * S),
   fun h X hX => stationary_of_hermitian (U * S) h X hX⟩

/-- **Abelian reduction:** for `1 × 1` links, stationarity holds iff
`z` is real, the finite analogue whose linearization is `d*F = 0`. -/
theorem abelian_reduction (z : ℂ) :
    (∀ X : Matrix (Fin 1) (Fin 1) ℂ, Xᴴ = -X →
      (X * !![z]).trace.re = 0) ↔ z.im = 0 := by
  constructor
  · intro h
    have hH := hermitian_of_stationary !![z] h
    have := congrFun (congrFun hH 0) 0
    simp [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2
    linarith
  · intro h X hX
    refine stationary_of_hermitian !![z] ?_ X hX
    ext i j
    fin_cases i <;> fin_cases j
    simp [Matrix.conjTranspose_apply]
    apply Complex.ext <;> simp [h]

end GppDiscreteYM

end

#print axioms GppDiscreteYM.hermitian_of_stationary
#print axioms GppDiscreteYM.stationary_of_hermitian
#print axioms GppDiscreteYM.discrete_yang_mills_iff
#print axioms GppDiscreteYM.abelian_reduction
