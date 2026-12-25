import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gleason's theorem: hard direction statement + finite cores (Google80)

**The hard direction, stated exactly** (`GleasonHardDirection`): in real
dimension `d ≥ 3`, every frame function — a nonnegative function `μ` on
unit vectors, even (`μ (-x) = μ x`, so it descends to rank-one projections),
summing to `1` over every orthonormal basis — is given by a density matrix:
a symmetric positive semidefinite `A` of trace `1` with `μ x = x ⬝ᵥ A *ᵥ x`.

This is a named open `Prop`, not a theorem: its proof (Gleason 1957) is the
hard analytic step and is not in Mathlib.  What *is* proved here is
everything finite around it:

* **Easy direction**: a density matrix gives a frame function on the
  standard basis, is even, and is nonnegative on unit vectors
  (`density_gives_frame_standard`, `density_even`, `density_nonneg`).
* **Uniqueness / polarization recovery**: a symmetric matrix is recovered
  exactly from its quadratic form on unit vectors
  (`symmetric_recovered_from_quadratic_form`), so the density matrix in the
  hard direction, if it exists, is unique (`density_unique`).
* **Dimension two really fails**: the Bloch-sphere function
  `f(n) = (1 + n_z³)/2` on unit `n : Fin 3 → ℝ` satisfies the antipodal
  frame condition `f(n) + f(-n) = 1` — which is the full frame condition
  for a qubit, whose orthonormal bases are antipodal pairs — but is not of
  the form `(1 + a ⬝ᵥ n)/2` for any vector `a`
  (`qubit_frame_not_linear`).  Hence `d ≥ 3` in the statement is necessary,
  and any proof must use genuinely higher-dimensional frame relations.
-/

namespace GppGoogle80.Gleason

open scoped BigOperators
open Matrix

/-- A frame function on `ℝ^d`: nonnegative on unit vectors, even, and
summing to `1` over every orthonormal basis.  Orthonormal bases are encoded
as matrices whose columns are orthonormal (`Bᵀ * B = 1`), which is the
finite encoding of "orthonormal basis" used throughout. -/
structure IsFrameFunction (d : ℕ) (μ : (Fin d → ℝ) → ℝ) : Prop where
  nonneg : ∀ x : Fin d → ℝ, x ⬝ᵥ x = 1 → 0 ≤ μ x
  even : ∀ x : Fin d → ℝ, μ (-x) = μ x
  sum_basis : ∀ B : Matrix (Fin d) (Fin d) ℝ, Bᵀ * B = 1 →
    ∑ i : Fin d, μ (fun j => B j i) = 1

/-- A density matrix: symmetric, positive semidefinite, trace one. -/
structure IsDensity (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : Prop where
  symmetric : Aᵀ = A
  posSemidef : A.PosSemidef
  trace_eq_one : A.trace = 1

/-- **Gleason hard direction (named open statement).**  For `d ≥ 3`, every
frame function is the quadratic form of a density matrix.  The named target
here; the finite cores below are the easy direction, uniqueness, and the
necessity of `d ≥ 3`. -/
def GleasonHardDirection (d : ℕ) : Prop :=
  3 ≤ d → ∀ μ : (Fin d → ℝ) → ℝ, IsFrameFunction d μ →
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsDensity d A ∧
      ∀ x : Fin d → ℝ, x ⬝ᵥ x = 1 → μ x = x ⬝ᵥ (A *ᵥ x)

/-! ## Easy direction -/

theorem density_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsDensity d A) (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have h := hA.posSemidef.dotProduct_mulVec_nonneg x
  simpa using h

theorem density_even {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : (-x) ⬝ᵥ (A *ᵥ (-x)) = x ⬝ᵥ (A *ᵥ x) := by
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Summing the quadratic form over the standard basis gives the trace,
hence `1` for a density matrix: the frame condition on the standard basis. -/
theorem density_gives_frame_standard {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsDensity d A) :
    ∑ i : Fin d, (Pi.single i 1) ⬝ᵥ (A *ᵥ (Pi.single i 1)) = 1 := by
  have h : ∀ i : Fin d, (Pi.single i (1:ℝ)) ⬝ᵥ (A *ᵥ (Pi.single i 1)) = A i i := by
    intro i
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  exact hA.trace_eq_one

/-! ## Polarization recovery and uniqueness -/

/-- Bilinear symmetry for a symmetric matrix. -/
theorem bilinear_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (x y : Fin d → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  conv_lhs => rw [← hA]
  exact dotProduct_transpose_mulVec A x y

/-- Polarization identity for a symmetric matrix. -/
theorem polarization {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (x y : Fin d → ℝ) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y))
      = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, bilinear_symm hA y x]
  ring

/-- The quadratic form of a symmetric matrix, on all vectors (not only unit
ones), determines every entry, by polarization. -/
theorem symmetric_recovered_from_quadratic_form {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : ∀ x : Fin d → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  have hbil : ∀ x y : Fin d → ℝ, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
    intro x y
    have h1 := polarization hA x y
    have h2 := polarization hB x y
    rw [h (x + y), h x, h y] at h1
    linarith [h1, h2]
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  simp [dotProduct, mulVec, Pi.single_apply] at hij
  exact hij

/-- Uniqueness of the density matrix in Gleason's conclusion, conditional
only on agreement on unit vectors being promoted to all vectors by
homogeneity: two densities agreeing on every unit vector are equal. -/
theorem density_unique {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsDensity d A) (hB : IsDensity d B)
    (h : ∀ x : Fin d → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) :
    A = B := by
  apply symmetric_recovered_from_quadratic_form hA.symmetric hB.symmetric
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · -- Scale to a unit vector; both sides are homogeneous of degree two.
    set r : ℝ := Real.sqrt (x ⬝ᵥ x) with hr
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hx (funext hcon)
      have hsum : x ⬝ᵥ x = ∑ j : Fin d, (x j) ^ 2 := by
        simp [dotProduct, sq]
      rw [hsum]
      exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hrpos : 0 < r := Real.sqrt_pos.mpr hxx
    have hunit : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hr2 : r ^ 2 = x ⬝ᵥ x := by rw [hr, Real.sq_sqrt hxx.le]
      rw [← hr2]
      field_simp [hrpos.ne']
    have hscale : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        (r⁻¹ • x) ⬝ᵥ (M *ᵥ (r⁻¹ • x)) = (r ^ 2)⁻¹ * (x ⬝ᵥ (M *ᵥ x)) := by
      intro M
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      field_simp
    have hu := h (r⁻¹ • x) hunit
    rw [hscale A, hscale B] at hu
    have hr2 : (r ^ 2 : ℝ)⁻¹ ≠ 0 := by positivity
    exact mul_left_cancel₀ hr2 hu

/-! ## Dimension two fails: the qubit counterexample -/

/-- The qubit frame function `f(n) = (1 + n_z³)/2` on the Bloch sphere. -/
noncomputable def qubitFrame (n : Fin 3 → ℝ) : ℝ := (1 + (n 2) ^ 3) / 2

theorem qubitFrame_antipodal (n : Fin 3 → ℝ) :
    qubitFrame n + qubitFrame (-n) = 1 := by
  unfold qubitFrame
  simp
  ring

theorem qubitFrame_nonneg_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    0 ≤ qubitFrame n ∧ qubitFrame n ≤ 1 := by
  have h2 : (n 2) ^ 2 ≤ 1 := by
    have hsum : n ⬝ᵥ n = (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum] at hn
    nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have habs : |(n 2) ^ 3| ≤ 1 := by
    rw [← sq_abs] at h2
    have hle : |n 2| ≤ 1 := by
      nlinarith [abs_nonneg (n 2), sq_abs (n 2)]
    calc |(n 2) ^ 3| = |n 2| ^ 3 := by rw [abs_pow]
      _ ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hle 3
      _ = 1 := one_pow 3
  unfold qubitFrame
  constructor <;> linarith [neg_abs_le ((n 2) ^ 3), le_abs_self ((n 2) ^ 3)]

/-- **No linear (density-matrix) form gives the qubit frame function.**
A qubit density matrix gives `f(n) = (1 + a ⬝ᵥ n)/2`; the cubic frame
function satisfies the antipodal frame condition but is not of this form.
Evaluating at `e_z`, at `(e_x + e_z)/√2` and at `e_x` forces `a_z = 1`,
`a_x = 0`, and then `(1 + 1/√2)/2 = (1 + (1/√2)³)/2`, false.  Hence
Gleason's `d ≥ 3` hypothesis is necessary. -/
theorem qubit_frame_not_linear :
    ¬ ∃ a : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 →
      qubitFrame n = (1 + a ⬝ᵥ n) / 2 := by
  rintro ⟨a, ha⟩
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- n = e_z
  have hz := ha ![0, 0, 1] (by simp [dotProduct, Fin.sum_univ_three])
  -- n = e_x
  have hx := ha ![1, 0, 0] (by simp [dotProduct, Fin.sum_univ_three])
  -- n = (e_x + e_z)/√2
  have hxz := ha ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] (by
    simp [dotProduct, Fin.sum_univ_three]
    field_simp
    linarith [hsqrt])
  simp [qubitFrame, dotProduct, Fin.sum_univ_three] at hz hx hxz
  -- hz : a 2 = 1, hx : a 0 = 0; substitute into hxz and derive a contradiction.
  have ha2 : a 2 = 1 := by linarith [hz]
  have ha0 : a 0 = 0 := by linarith [hx]
  rw [ha0, ha2] at hxz
  have hne : (1 : ℝ) / Real.sqrt 2 ≠ (1 / Real.sqrt 2) ^ 3 := by
    intro hcon
    have h1 : (1 : ℝ) / Real.sqrt 2 < 1 := by
      rw [div_lt_one hsqrtpos]
      nlinarith [hsqrt, hsqrtpos, mul_self_nonneg (Real.sqrt 2 - 1)]
    have hpos : (0:ℝ) < 1 / Real.sqrt 2 := by positivity
    have hcube : (1 / Real.sqrt 2) ^ 3 < 1 / Real.sqrt 2 := by
      have : (1 / Real.sqrt 2) ^ 3
          = (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) ^ 2) := by ring
      rw [this]
      apply mul_lt_of_lt_one_right hpos
      nlinarith [h1, hpos]
    linarith [hcon ▸ hcube]
  apply hne
  simp only [one_div, inv_pow]
  have h := hxz
  simp only [zero_mul, one_mul, zero_add] at h
  exact h.symm

end GppGoogle80.Gleason
