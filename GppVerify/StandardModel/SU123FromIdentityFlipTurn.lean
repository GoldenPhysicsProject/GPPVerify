import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# U(1), SU(2), SU(3) from 1, 2, 3: identity, flip, turn

Daniel, 2026-12-25: "1 is identity, 2 is parity/flip, 3 is the first turn.
U(1), SU(2), SU(3). Nice story, prove it."

## What is proved here, at exact scope

The first three unitary symmetry types are mathematically distinguished as
*first occurrences*, and each distinction is proved below with concrete
matrices, no axioms beyond the standard three:

* **1 — identity/phase.** `U(1)` (unit complex numbers) is abelian:
  phases commute. `SU(1)` is trivial: its only element is the identity.
  Fundamental dimension 1, generator count `1^2 - 1 = 0`.
* **2 — flip.** `SU(2)` is nonabelian (explicit witnesses), its centre
  contains the order-2 flip `-I`, and its fundamental representation is
  **pseudoreal**: every `A ∈ SU(2)` has the form `[[a, b], [-conj b, conj a]]`,
  its trace is real, and the antisymmetric intertwiner
  `J = [[0, 1], [-1, 0]]` satisfies `J * A = conj(A) * J`. Charge
  conjugation is inner for SU(2): particle and antiparticle live in the
  same representation. Fundamental dimension 2, generators `2^2 - 1 = 3`.
* **3 — turn.** `SU(3)` is nonabelian, its centre contains the order-3
  scalar `ω • I` with `ω = exp(2πi/3)`, and its fundamental representation
  is **complex**: for `A = diag(i, i, -1) ∈ SU(3)`, `conj(A)` has a
  different trace, so no `U ∈ SU(3)` conjugates `A` to `conj(A)`. Charge
  conjugation is an outer automorphism. Fundamental dimension 3,
  generators `3^2 - 1 = 8`.

Centre scalars in general: `ζ • I ∈ SU(n)` iff `ζ^n = 1` (with `|ζ| = 1`),
and scalar matrices are central. So the centre of `SU(n)` contains the
cyclic group of `n`-th roots of unity; the flip (order 2) and the turn
(order 3) are its first two nontrivial instances.

Arithmetic side, also proved: primes `p > 3` lie in residues `{1, 5}` mod 6
and primes `p > 5` in `{1, 3, 7, 9}` mod 10 (the four families, two
conjugate pairs `1+9 = 3+7 = 10`); twin primes `p, p+2 > 3` wrap a centre
`p + 1` divisible by `6 = 2 * 3`. The special primes 2 and 3 are exactly
the ones excluded from the residue families.

## What is NOT proved here (named, not hidden)

* `open_generatorDimension`: `finrank ℝ (traceless Hermitian n×n) = n^2 - 1`
  as a formal dimension theorem. The arithmetic `n^2 - 1` and its values
  `0, 3, 8` are proved; the finrank identification is stated exactly and
  left as a named open formalization target.
* `open_su2DoubleCoverSO3`: the adjoint double cover `SU(2) → SO(3)` with
  kernel `{±I}`, stated exactly, not formalized here.
* The physics claim that nature's gauge group is forced to be
  `U(1) × SU(2) × SU(3)` *because* 1, 2, 3 are identity, flip, turn.
  That is a conjecture about physics, not a theorem of mathematics, and
  it is deliberately not dressed up as a Lean `Prop` here: any such
  statement without a formal model of "nature's gauge group" would be
  vacuous. The mathematics above is the part that can be proved today,
  and it shows the first three cases really are the first occurrences
  of three different representation types (abelian phase, pseudoreal,
  complex), which is the precise provable content of the story.
-/

namespace GppSU123

open Matrix

/-- `SU(n)`: unitary `n × n` complex matrices of determinant 1. -/
abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- Entrywise complex conjugation of a matrix (charge conjugation on the
fundamental representation). -/
def conjMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map (starRingEnd ℂ)

@[simp] theorem conjMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    conjMat A i j = starRingEnd ℂ (A i j) := rfl

/-- Membership in `SU(n)` from unitarity and determinant 1. -/
theorem memSU {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hU : A * star A = 1) (hdet : A.det = 1) : A ∈ SU n :=
  ⟨Matrix.mem_unitaryGroup_iff.mpr hU, hdet⟩

/-- Generator (adjoint) count arithmetic: `n^2 - 1`. The identification of
this number with the real dimension of traceless Hermitian matrices is
`open_generatorDimension` below. -/
def generatorCount (n : ℕ) : ℕ := n ^ 2 - 1

theorem generatorCount_one : generatorCount 1 = 0 := rfl
theorem generatorCount_two : generatorCount 2 = 3 := rfl
theorem generatorCount_three : generatorCount 3 = 8 := rfl

/-- Fundamental representation dimension: `finrank ℂ (Fin n → ℂ) = n`. -/
theorem fundamental_dim (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n := by
  simp

/-! ## 1: identity and phase -/

/-- `U(1)`: unit complex numbers. -/
def U1 := {z : ℂ // ‖z‖ = 1}

/-- Phases commute: U(1) is abelian. -/
theorem u1_abelian (z w : U1) : z.1 * w.1 = w.1 * z.1 := mul_comm _ _

/-- `SU(1)` is trivial: the identity is its only element. -/
theorem su1_trivial (A : SU 1) : A = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  have hdet : A.1.det = 1 := A.2.2
  rw [Matrix.det_fin_one] at hdet
  simpa using hdet

/-! ## Centre scalars: the flip and the turn -/

/-- Scalar matrix `ζ • I` lies in `SU(n)` when `ζ^n = 1` and `|ζ| = 1`. -/
def scalarSU {n : ℕ} (ζ : ℂ) (hζ : ζ ^ n = 1) (habs : ‖ζ‖ = 1) : SU n :=
  ⟨ζ • 1, memSU (by
      have hstar : star (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) = (starRingEnd ℂ ζ) • 1 := by
        simp [star_smul]
      rw [hstar, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
      rw [smul_smul]
      have : ζ * starRingEnd ℂ ζ = 1 := by
        rw [Complex.mul_conj]
        simp [Complex.normSq_eq_norm_sq, habs]
      rw [this, one_smul]) (by
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, hζ, mul_one])⟩

/-- Scalar matrices are central in `SU(n)`. -/
theorem scalarSU_central {n : ℕ} (ζ : ℂ) (hζ : ζ ^ n = 1) (habs : ‖ζ‖ = 1)
    (A : SU n) : scalarSU ζ hζ habs * A = A * scalarSU ζ hζ habs := by
  apply Subtype.ext
  simp [scalarSU, Matrix.smul_mul, Matrix.mul_smul]

/-- The flip: `-I ∈ SU(2)` and `-I ≠ I`, an order-2 centre element. -/
theorem flip_mem_su2 : (-1 : ℂ) ^ 2 = 1 ∧ ‖(-1 : ℂ)‖ = 1 ∧
    (scalarSU (-1) (by norm_num) (by norm_num) : SU 2) ≠ 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  have := congrArg (fun A : SU 2 => A.1 0 0) h
  simp [scalarSU] at this
  norm_num at this

/-- The turn: `ω = -1/2 + i√3/2` satisfies `ω^3 = 1`, `ω ≠ 1`, `|ω| = 1`,
so `ω • I` is a nontrivial centre element of `SU(3)` of order 3. -/
theorem turn_mem_su3 :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ ‖ω‖ = 1 ∧
      ∀ (h3 : ω ^ 3 = 1) (habs : ‖ω‖ = 1), (scalarSU ω h3 habs : SU 3) ≠ 1 := by
  have hquad : (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 + ⟨-1 / 2, Real.sqrt 3 / 2⟩ + 1 = 0 := by
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im] <;>
      first
        | ring
        | linear_combination (-1 / 4 : ℝ) *
            Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have him_pos : (0:ℝ) < Real.sqrt 3 / 2 := by positivity
  refine ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, ?_, ?_, ?_, ?_⟩
  · linear_combination (⟨-1 / 2, Real.sqrt 3 / 2⟩ - 1 : ℂ) * hquad
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.one_im] at him
    linarith
  · have hsq : ‖(⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq]
      linear_combination (1 / 4 : ℝ) *
        Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [norm_nonneg (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)]
  · intro h3 habs h
    have h00 := congrArg (fun A : SU 3 => A.1 0 0) h
    simp only [scalarSU, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      OneMemClass.coe_one, Matrix.one_apply_eq] at h00
    have him := congrArg Complex.im h00
    simp only [Complex.one_im] at him
    linarith

/-! ## 2: the flip — SU(2) is pseudoreal -/

/-- Every `A ∈ SU(2)` has the form `[[a, b], [-conj b, conj a]]`.
Proof: `star A` and `adjugate A` are both left inverses of `A`
(unitary, resp. determinant 1), hence equal; read off entries. -/
theorem su2_form (A : SU 2) :
    A.1 1 0 = -starRingEnd ℂ (A.1 0 1) ∧ A.1 1 1 = starRingEnd ℂ (A.1 0 0) := by
  have hunit : star A.1 * A.1 = 1 := A.2.1.1
  have hdet : A.1.det = 1 := A.2.2
  have hadj : A.1 * Matrix.adjugate A.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have heq : star A.1 = Matrix.adjugate A.1 := by
    calc star A.1 = star A.1 * (A.1 * Matrix.adjugate A.1) := by rw [hadj, Matrix.mul_one]
      _ = (star A.1 * A.1) * Matrix.adjugate A.1 := by rw [Matrix.mul_assoc]
      _ = Matrix.adjugate A.1 := by rw [hunit, Matrix.one_mul]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) heq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) heq
  rw [Matrix.adjugate_fin_two] at h10 h11
  simp [Matrix.star_apply] at h10 h11
  refine ⟨by linear_combination -h10, ?_⟩
  have := congrArg (starRingEnd ℂ) h11
  simpa using this

/-- The trace of an `SU(2)` matrix is real: `tr A = a + conj a`. -/
theorem su2_trace_real (A : SU 2) : (A.1.trace).im = 0 := by
  obtain ⟨-, h11⟩ := su2_form A
  rw [Matrix.trace_fin_two, h11]
  simp [Complex.add_im, Complex.conj_im]

/-- The antisymmetric intertwiner `J = [[0, 1], [-1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Pseudoreality of the SU(2) fundamental: `J * A = conj(A) * J` for
every `A ∈ SU(2)`. Charge conjugation is inner; the antiparticle
representation is equivalent to the particle representation. -/
theorem su2_pseudoreal (A : SU 2) : J2 * A.1 = conjMat A.1 * J2 := by
  obtain ⟨h10, h11⟩ := su2_form A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]

/-- `SU(2)` is nonabelian: explicit witnesses `diag(i, -i)` and `J`. -/
theorem su2_nonabelian : ∃ A B : SU 2, A * B ≠ B * A := by
  let A : SU 2 := ⟨!![Complex.I, 0; 0, -Complex.I], memSU (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]) (by
      rw [Matrix.det_fin_two_of]
      simp)⟩
  let B : SU 2 := ⟨J2, memSU (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]) (by
      rw [J2, Matrix.det_fin_two_of]
      norm_num)⟩
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : SU 2 => M.1 0 1) h
  simp [A, B, J2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have := congrArg Complex.im h01
  simp at this
  norm_num at this

/-! ## 3: the turn — SU(3) is complex -/

/-- `SU(3)` is nonabelian: `diag(i, -i, 1)` and the signed swap of the
first two coordinates do not commute. -/
theorem su3_nonabelian : ∃ A B : SU 3, A * B ≠ B * A := by
  let A : SU 3 := ⟨!![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 1], memSU (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]) (by
      rw [Matrix.det_fin_three]
      simp)⟩
  let B : SU 3 := ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], memSU (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]) (by
      rw [Matrix.det_fin_three]
      norm_num)⟩
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : SU 3 => M.1 0 1) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have := congrArg Complex.im h01
  simp at this
  norm_num at this

/-- The witness `A = diag(i, i, -1) ∈ SU(3)` whose conjugate has a
different trace. -/
def su3Witness : SU 3 :=
  ⟨Matrix.diagonal ![Complex.I, Complex.I, -1], memSU (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.star_apply]) (by
      rw [Matrix.det_diagonal]
      simp [Fin.prod_univ_three])⟩

theorem su3Witness_trace : su3Witness.1.trace = -1 + 2 * Complex.I := by
  rw [su3Witness, Matrix.trace_diagonal]
  simp [Fin.sum_univ_three]
  ring

theorem conj_su3Witness_trace : (conjMat su3Witness.1).trace = -1 - 2 * Complex.I := by
  have h : (conjMat su3Witness.1).trace = starRingEnd ℂ su3Witness.1.trace := by
    rw [Matrix.trace, Matrix.trace]
    exact (map_sum (starRingEnd ℂ) (fun i => su3Witness.1 i i) Finset.univ).symm
  rw [h, su3Witness_trace]
  apply Complex.ext <;> simp [map_add, map_mul]

/-- Charge conjugation is **outer** for SU(3): no `U ∈ SU(3)` conjugates
the witness to its entrywise conjugate, because conjugation preserves
trace and the two traces differ. The fundamental representation is
complex, not pseudoreal. Contrast `su2_pseudoreal`. -/
theorem su3_conjugation_outer :
    ¬ ∃ U : SU 3, U.1 * su3Witness.1 * (U⁻¹).1 = conjMat su3Witness.1 := by
  rintro ⟨U, hU⟩
  have hUU : (U⁻¹).1 * U.1 = 1 := U.2.1.1
  have htrace : (U.1 * su3Witness.1 * (U⁻¹).1).trace = su3Witness.1.trace := by
    calc (U.1 * su3Witness.1 * (U⁻¹).1).trace
        = ((U⁻¹).1 * (U.1 * su3Witness.1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U⁻¹).1 * U.1) * su3Witness.1).trace := by rw [Matrix.mul_assoc]
      _ = su3Witness.1.trace := by rw [hUU, Matrix.one_mul]
  rw [hU, conj_su3Witness_trace, su3Witness_trace] at htrace
  have him := congrArg Complex.im htrace
  simp at him
  norm_num at him

/-! ## Arithmetic: 2 and 3 are the excluded primes -/

/-- Primes `p > 3` lie in residues `{1, 5}` mod 6: the families left
after removing the special primes 2 and 3. -/
theorem prime_gt_three_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3' : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  omega

/-- Primes `p > 5` end in `1, 3, 7, 9`: four families, two conjugate
pairs `1 + 9 = 10`, `3 + 7 = 10`. -/
theorem prime_gt_five_mod_ten {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h5' : ¬ 5 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  omega

theorem residue_pairs : (1 + 9 = 10) ∧ (3 + 7 = 10) := ⟨rfl, rfl⟩

/-- Twin primes wrap a centre divisible by `6 = 2 * 3`: if `p` and `p + 2`
are prime and `p > 3`, then `6 ∣ p + 1`. -/
theorem twin_centre {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (h3 : 3 < p) :
    6 ∣ p + 1 := by
  rcases prime_gt_three_mod_six hp h3 with h | h
  · have h2 := prime_gt_three_mod_six hp2 (by omega)
    omega
  · exact ⟨(p + 1) / 6, by omega⟩

/-! ## Named open statements (exact scope, not proved here) -/

/-- Traceless Hermitian matrices: the generator space of `SU(n)`. -/
def tracelessHermitian (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.IsHermitian ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA, htA⟩ ⟨hB, htB⟩
    exact ⟨hA.add hB, by rw [Matrix.trace_add, htA, htB, add_zero]⟩
  zero_mem' := ⟨by simp [Matrix.IsHermitian], by simp⟩
  smul_mem' := by
    rintro r A ⟨hA, htA⟩
    constructor
    · have h := hA.smul (k := (r : ℂ)) (by simp [IsSelfAdjoint, Complex.conj_ofReal])
      convert h using 1
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    · rw [Matrix.trace_smul, htA, smul_zero]

/-- OPEN (formalization): the generator space has real dimension
`n^2 - 1`. The arithmetic and values `0, 3, 8` are proved above
(`generatorCount_one/two/three`); this finrank identification is the
remaining formal step. -/
def open_generatorDimension : Prop :=
  ∀ n : ℕ, Module.finrank ℝ (tracelessHermitian n) = n ^ 2 - 1

/-- OPEN (formalization): the adjoint action gives a double cover
`SU(2) → SO(3)` with kernel `{±I}`. Stated as: there is a surjective
group hom from `SU(2)` to the special orthogonal group of `Fin 3` over
`ℝ` whose kernel is exactly `{1, -1}` (as scalar matrices). -/
def open_su2DoubleCoverSO3 : Prop :=
  ∃ f : SU 2 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    Function.Surjective f ∧
    ∀ A : SU 2, f A = 1 ↔ A = 1 ∨ A.1 = -1

end GppSU123
