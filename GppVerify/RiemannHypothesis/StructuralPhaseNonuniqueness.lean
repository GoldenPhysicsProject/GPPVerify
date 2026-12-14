/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Structural phase nonuniqueness for a two-sheet sewing operator

Theorem A of the Daniel/Ooguri Haar-phase investigation
(`haar-phase-investigation-2026-12-14.md`). Finite form: `ι` is a finite
index set (a finite set of primes), the doubled space is `ι ⊕ ι`, and a
sewing operator is the off-diagonal block matrix `J = [[0, A], [A, 0]]`
with `A` Hermitian. For a phase assignment `θ : ι → ℝ`, `D_θ` is the
per-prime phase unitary acting by `e^{iθ_p}` on the `p`-component of each
sheet, and `J_θ = D_θ J D_θᴴ`.

What is proved, with hypotheses explicit at each statement:

* `D_θ` is unitary and commutes with the sheet swap (inversion).
* `J_θ` is again off-diagonal, with block `A_θ` whose entries are
  `(A_θ)_{pq} = e^{i(θ_p - θ_q)} A_{pq}`; `J_θ` is Hermitian when `A` is,
  indefinite when `A ≠ 0`, and inversion-compatible:
  `S J_θ S = J_θ` for the sheet swap `S`.
* `J_θ` is unitarily equivalent to `J` (witness `D_θ`), and their
  characteristic polynomials agree, so their spectra with algebraic
  multiplicities agree.
* Operator equality is a different statement and fails in general:
  if `A_{pq} ≠ 0` and `e^{iθ_p} ≠ e^{iθ_q}` then `J_θ ≠ J`.
* Equality of the two-packet quadratic form at a fixed packet is also a
  different statement: the packet supported at `p` on one sheet and `q`
  on the other sees the relative phase explicitly, and in the concrete
  two-mode example the form flips sign, `+2` to `-2`, while the
  characteristic polynomial is unchanged. Unitary equivalence therefore
  does not fix the discriminator; the relative phase between distinct
  primes is not determined by self-adjointness, indefiniteness,
  off-diagonal form, inversion compatibility, and spectrum together.
-/

namespace GppStructuralPhase

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The per-prime phase `e^{iθ_p}`. -/
noncomputable def phase (θ : ι → ℝ) (p : ι) : ℂ :=
  Complex.exp (θ p * Complex.I)

/-- The diagonal per-prime phase unitary on one sheet. -/
noncomputable def phaseDiag (θ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (phase θ)

/-- The per-prime phase unitary on the doubled space, acting by the same
phase on each sheet. -/
noncomputable def doubledPhase (θ : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks (phaseDiag θ) 0 0 (phaseDiag θ)

/-- The sheet swap: the two-sheet involution. -/
def sheetSwap : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- The sewing operator `J = [[0, A], [A, 0]]`. -/
def sewing (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 A A 0

/-- The phase-conjugated block `A_θ = D A Dᴴ` on one sheet. -/
noncomputable def conjugatedBlock (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  phaseDiag θ * A * (phaseDiag θ)ᴴ

/-- The phase-conjugated sewing operator `J_θ = D_θ J D_θᴴ`. -/
noncomputable def sewingTheta (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  doubledPhase θ * sewing A * (doubledPhase θ)ᴴ

/-- The quadratic form of an operator at a fixed vector. -/
def quadForm (J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : ι ⊕ ι → ℂ) : ℂ :=
  star v ⬝ᵥ (J *ᵥ v)

/-- The two-packet vector supported at `p` on the first sheet and `q` on
the second. -/
def twoPacket (p q : ι) : ι ⊕ ι → ℂ :=
  Sum.elim (Pi.single p 1) (Pi.single q 1)

theorem phase_mul_star_phase (θ : ι → ℝ) (p q : ι) :
    phase θ p * star (phase θ q) =
      Complex.exp ((θ p - θ q : ℝ) * Complex.I) := by
  simp only [phase, RCLike.star_def, ← Complex.exp_conj]
  rw [← Complex.exp_add]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]
  ring

theorem phaseDiag_conjTranspose (θ : ι → ℝ) :
    (phaseDiag θ)ᴴ = Matrix.diagonal (fun p => star (phase θ p)) := by
  ext p q
  by_cases h : p = q <;> simp [phaseDiag, Matrix.conjTranspose, h]

/-- The one-sheet phase diagonal is unitary. -/
theorem phaseDiag_unitary (θ : ι → ℝ) :
    (phaseDiag θ)ᴴ * phaseDiag θ = 1 ∧
      phaseDiag θ * (phaseDiag θ)ᴴ = 1 := by
  have h : ∀ p, star (phase θ p) * phase θ p = 1 ∧
      phase θ p * star (phase θ p) = 1 := by
    intro p
    have hnorm : ‖phase θ p‖ = 1 := by
      simp [phase, Complex.norm_exp]
    constructor
    · rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp [Complex.normSq_eq_norm_sq, hnorm]
    · rw [RCLike.star_def, Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq, hnorm]
  constructor
  · rw [phaseDiag_conjTranspose, phaseDiag, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simpa [RCLike.star_def] using (h p).1
    · simp [hpq]
  · rw [phaseDiag_conjTranspose, phaseDiag, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simpa [RCLike.star_def] using (h p).2
    · simp [hpq]

/-- The doubled phase operator is unitary. -/
theorem doubledPhase_unitary (θ : ι → ℝ) :
    (doubledPhase θ)ᴴ * doubledPhase θ = 1 ∧
      doubledPhase θ * (doubledPhase θ)ᴴ = 1 := by
  obtain ⟨h1, h2⟩ := phaseDiag_unitary (ι := ι) θ
  constructor <;>
    simp [doubledPhase, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, h1, h2]

/-- The doubled phase operator commutes with the sheet swap: per-prime
phases are compatible with the inversion. -/
theorem doubledPhase_commutes_swap (θ : ι → ℝ) :
    doubledPhase θ * sheetSwap = sheetSwap * doubledPhase θ := by
  simp [doubledPhase, sheetSwap, Matrix.fromBlocks_multiply]

theorem sheetSwap_mul_self :
    (sheetSwap : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * sheetSwap = 1 := by
  simp [sheetSwap, Matrix.fromBlocks_multiply]

/-- The sewing operator is Hermitian when its block is. -/
theorem sewing_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (sewing A).IsHermitian := by
  simp [Matrix.IsHermitian, sewing, Matrix.fromBlocks_conjTranspose, hA.eq]

/-- Entry formula for the conjugated block:
`(A_θ)_{pq} = e^{i(θ_p - θ_q)} A_{pq}`. The relative phase between
distinct primes moves by exactly `θ_p - θ_q`. -/
theorem conjugatedBlock_apply (θ : ι → ℝ) (A : Matrix ι ι ℂ) (p q : ι) :
    conjugatedBlock θ A p q =
      Complex.exp ((θ p - θ q : ℝ) * Complex.I) * A p q := by
  rw [conjugatedBlock, phaseDiag_conjTranspose]
  simp only [phaseDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [← phase_mul_star_phase]
  ring

/-- The conjugated block is Hermitian when `A` is. -/
theorem conjugatedBlock_isHermitian {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (θ : ι → ℝ) :
    (conjugatedBlock θ A).IsHermitian := by
  rw [Matrix.IsHermitian, conjugatedBlock, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
    Matrix.mul_assoc]

/-- `J_θ` is off-diagonal with block `A_θ` on both off-diagonal blocks. -/
theorem sewingTheta_eq_fromBlocks (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    sewingTheta θ A =
      Matrix.fromBlocks 0 (conjugatedBlock θ A) (conjugatedBlock θ A) 0 := by
  simp [sewingTheta, doubledPhase, sewing, conjugatedBlock,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

/-- `J_θ` is Hermitian when `A` is. -/
theorem sewingTheta_isHermitian {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (θ : ι → ℝ) :
    (sewingTheta θ A).IsHermitian := by
  rw [sewingTheta_eq_fromBlocks]
  exact sewing_isHermitian (conjugatedBlock_isHermitian hA θ)

/-- Inversion compatibility of `J`: `S J S = J`. -/
theorem swap_sewing_swap (A : Matrix ι ι ℂ) :
    sheetSwap * sewing A * sheetSwap = sewing A := by
  simp [sheetSwap, sewing, Matrix.fromBlocks_multiply]

/-- Inversion compatibility of `J_θ`: `S J_θ S = J_θ`. -/
theorem swap_sewingTheta_swap (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    sheetSwap * sewingTheta θ A * sheetSwap = sewingTheta θ A := by
  rw [sewingTheta_eq_fromBlocks]
  exact swap_sewing_swap _

/-- `J_θ` is unitarily equivalent to `J`, with witness `D_θ`. This is
unitary equivalence, not operator equality. -/
theorem sewingTheta_unitary_equiv (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        sewingTheta θ A = U * sewing A * Uᴴ :=
  ⟨doubledPhase θ, (doubledPhase_unitary θ).1,
    (doubledPhase_unitary θ).2, rfl⟩

/-- Equality of spectra, in characteristic-polynomial form: `J_θ` and
`J` have the same characteristic polynomial, hence the same eigenvalues
with algebraic multiplicities. -/
theorem charpoly_sewingTheta (θ : ι → ℝ) (A : Matrix ι ι ℂ) :
    (sewingTheta θ A).charpoly = (sewing A).charpoly := by
  obtain ⟨h1, h2⟩ := doubledPhase_unitary (ι := ι) θ
  let U : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ˣ :=
    ⟨doubledPhase θ, (doubledPhase θ)ᴴ, h2, h1⟩
  have hU : (U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)⁻¹ = (doubledPhase θ)ᴴ :=
    Matrix.inv_eq_right_inv h2
  rw [sewingTheta, ← hU]
  exact Matrix.charpoly_units_conj U (sewing A)

/-- Operator equality fails in general: a nonzero coupling between
distinct primes whose phases differ is moved by the conjugation. -/
theorem sewingTheta_ne_of_entry {A : Matrix ι ι ℂ} {θ : ι → ℝ}
    {p q : ι} (hA : A p q ≠ 0) (hθ : phase θ p ≠ phase θ q) :
    sewingTheta θ A ≠ sewing A := by
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl p)) (Sum.inr q)
  rw [sewingTheta_eq_fromBlocks] at hEntry
  simp only [sewing, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr] at hEntry
  rw [conjugatedBlock_apply] at hEntry
  have hphase : Complex.exp ((θ p - θ q : ℝ) * Complex.I) ≠ 1 := by
    intro hexp
    apply hθ
    have h := phase_mul_star_phase θ p q
    rw [hexp] at h
    have hq : phase θ q * star (phase θ q) = 1 := by
      have hnorm : ‖phase θ q‖ = 1 := by simp [phase, Complex.norm_exp]
      rw [RCLike.star_def, Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq, hnorm]
    have : phase θ p * star (phase θ q) =
        phase θ q * star (phase θ q) := by rw [h, hq]
    exact mul_right_cancel₀ (by
      simp [phase, Complex.exp_ne_zero]) this
  exact hphase (mul_right_cancel₀ hA (by simpa using hEntry))

/-- The quadratic form of a sewing operator at a pair of sheet vectors. -/
theorem quadForm_sewing_pair (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    quadForm (sewing A) (Sum.elim x y) =
      star x ⬝ᵥ (A *ᵥ y) + star y ⬝ᵥ (A *ᵥ x) := by
  simp [quadForm, sewing, Matrix.fromBlocks_mulVec, dotProduct,
    Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- The two-packet quadratic form of `J` sees the two cross-couplings. -/
theorem twoPacket_quadForm_sewing (A : Matrix ι ι ℂ) (p q : ι) :
    quadForm (sewing A) (twoPacket p q) = A p q + A q p := by
  rw [twoPacket, quadForm_sewing_pair]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ]

/-- The two-packet quadratic form of `J_θ` at the same fixed packet sees
the relative phase explicitly. Equality of this form with the form of
`J` is not implied by unitary equivalence or equality of spectra. -/
theorem twoPacket_quadForm_sewingTheta (θ : ι → ℝ) (A : Matrix ι ι ℂ)
    (p q : ι) :
    quadForm (sewingTheta θ A) (twoPacket p q) =
      Complex.exp ((θ p - θ q : ℝ) * Complex.I) * A p q +
        Complex.exp ((θ q - θ p : ℝ) * Complex.I) * A q p := by
  rw [sewingTheta_eq_fromBlocks, ← sewing, twoPacket_quadForm_sewing,
    conjugatedBlock_apply, conjugatedBlock_apply]

theorem star_vecMul_of_isHermitian {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ᵥ* A = star (A *ᵥ x) := by
  ext i
  simp only [Matrix.vecMul, dotProduct, Matrix.mulVec,
    Pi.star_apply, RCLike.star_def, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := hA.apply i j
  rw [RCLike.star_def] at h
  rw [← h]
  simp [map_mul, mul_comm]

theorem star_dotProduct_self_pos {z : ι → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ z).re := by
  have hsum : star z ⬝ᵥ z = ∑ i, (Complex.normSq (z i) : ℂ) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  rw [hsum, ← Complex.ofReal_sum]
  simp only [Complex.ofReal_re]
  apply Finset.sum_pos'
  · intro i _
    exact Complex.normSq_nonneg _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact ⟨i, Finset.mem_univ i, by
      simp [Complex.normSq_pos.mpr (by simpa using hi)]⟩

/-- Indefiniteness of `J`: for nonzero Hermitian `A` the quadratic form
takes both signs. -/
theorem sewing_indefinite {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hA0 : A ≠ 0) :
    ∃ u v : ι ⊕ ι → ℂ,
      0 < (quadForm (sewing A) u).re ∧
        (quadForm (sewing A) v).re < 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℂ, A *ᵥ x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hA0
    ext p q
    have h := congrFun (hcon (Pi.single q 1)) p
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply,
      Finset.sum_ite_eq] using h
  set z := A *ᵥ x with hz
  have hquad : ∀ s : ℂ, quadForm (sewing A) (Sum.elim z (s • x)) =
      s * (star z ⬝ᵥ z) + star s * (star z ⬝ᵥ z) := by
    intro s
    rw [quadForm_sewing_pair]
    have h1 : A *ᵥ (s • x) = s • z := by
      rw [hz, Matrix.mulVec_smul]
    have h2 : star (s • x) ⬝ᵥ (A *ᵥ z) = star s * (star z ⬝ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, star_vecMul_of_isHermitian hA, h1]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        RCLike.star_def, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, h2]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.star_def, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨Sum.elim z ((1 : ℂ) • x), Sum.elim z ((-1 : ℂ) • x), ?_, ?_⟩
  · rw [hquad]
    simp [star_dotProduct_self_pos hx]
  · rw [hquad]
    have hpos := star_dotProduct_self_pos hx
    simp only [star_neg, star_one, neg_mul, one_mul]
    simp [hpos]

/-- Indefiniteness of `J_θ`: the same sign behaviour, since `J_θ` is the
sewing operator of the nonzero Hermitian block `A_θ`. -/
theorem sewingTheta_indefinite {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hA0 : A ≠ 0) (θ : ι → ℝ) :
    ∃ u v : ι ⊕ ι → ℂ,
      0 < (quadForm (sewingTheta θ A) u).re ∧
        (quadForm (sewingTheta θ A) v).re < 0 := by
  rw [sewingTheta_eq_fromBlocks, ← sewing]
  apply sewing_indefinite (conjugatedBlock_isHermitian hA θ)
  intro hzero
  obtain ⟨p, q, hpq⟩ : ∃ p q, A p q ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hA0 (Matrix.ext hcon)
  have hEntry := congrFun (congrFun hzero p) q
  rw [conjugatedBlock_apply] at hEntry
  simp only [Matrix.zero_apply] at hEntry
  exact hpq (by
    simpa using mul_eq_zero.mp hEntry |>.resolve_left
      (Complex.exp_ne_zero _))

/-- The discriminator distinction in one concrete two-mode example: with
`A = [[0,1],[1,0]]` and phases `θ = (0, π)`, the two-packet quadratic
form at the fixed packet flips sign from `+2` to `-2`, the operators are
unequal, and the characteristic polynomials agree. Equality of spectra
and unitary equivalence do not imply equality of the discriminator. -/
theorem discriminator_sign_flip_example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let θ : Fin 2 → ℝ := ![0, Real.pi]
    quadForm (sewing A) (twoPacket 0 1) = 2 ∧
      quadForm (sewingTheta θ A) (twoPacket 0 1) = -2 ∧
      sewingTheta θ A ≠ sewing A ∧
      (sewingTheta θ A).charpoly = (sewing A).charpoly := by
  intro A θ
  refine ⟨?_, ?_, ?_, charpoly_sewingTheta θ A⟩
  · rw [twoPacket_quadForm_sewing]
    norm_num [A]
  · rw [twoPacket_quadForm_sewingTheta]
    simp only [A, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]
    norm_num [Complex.exp_pi_mul_I, Complex.exp_neg]
  · apply sewingTheta_ne_of_entry (p := 0) (q := 1)
    · norm_num [A]
    · simp [phase, θ, Complex.exp_pi_mul_I]
      norm_num

end GppStructuralPhase

#print axioms GppStructuralPhase.phaseDiag_unitary
#print axioms GppStructuralPhase.doubledPhase_unitary
#print axioms GppStructuralPhase.doubledPhase_commutes_swap
#print axioms GppStructuralPhase.sewing_isHermitian
#print axioms GppStructuralPhase.conjugatedBlock_apply
#print axioms GppStructuralPhase.conjugatedBlock_isHermitian
#print axioms GppStructuralPhase.sewingTheta_eq_fromBlocks
#print axioms GppStructuralPhase.sewingTheta_isHermitian
#print axioms GppStructuralPhase.swap_sewing_swap
#print axioms GppStructuralPhase.swap_sewingTheta_swap
#print axioms GppStructuralPhase.sewingTheta_unitary_equiv
#print axioms GppStructuralPhase.charpoly_sewingTheta
#print axioms GppStructuralPhase.sewingTheta_ne_of_entry
#print axioms GppStructuralPhase.quadForm_sewing_pair
#print axioms GppStructuralPhase.twoPacket_quadForm_sewing
#print axioms GppStructuralPhase.twoPacket_quadForm_sewingTheta
#print axioms GppStructuralPhase.sewing_indefinite
#print axioms GppStructuralPhase.sewingTheta_indefinite
#print axioms GppStructuralPhase.discriminator_sign_flip_example
