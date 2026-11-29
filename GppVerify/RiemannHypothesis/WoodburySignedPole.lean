/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from Heart of the Cosmos / Grok,
GPT/D2, audited by Touchstone and Turbo)
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The rank-two Woodbury inverse for the signed pole, and its parity split

Finite-dimensional form (as scoped): `G` a symmetric positive-definite real matrix, `c s : n → ℝ`,
`U = (c, s)` the `n × 2` matrix with columns `c`, `s`, `J = diag(2, −2)`, and

  `B = G + U J Uᵀ = G + 2 c cᵀ − 2 s sᵀ`.

* `isUnit_B_iff` and `woodbury_inv` (**2a**): with `Q = J⁻¹ + Uᵀ G⁻¹ U` (a `2 × 2` matrix), `B` is
  invertible iff `Q` is, and then `B⁻¹ = G⁻¹ − G⁻¹ U Q⁻¹ Uᵀ G⁻¹`; for `Y : n × M`,
  `Yᵀ B⁻¹ Y = Yᵀ G⁻¹ Y − Vᵀ Q⁻¹ V` with `V = Uᵀ G⁻¹ Y` (`moment_form`).
* **2b** (parity split): if `R` is an orthogonal involution commuting with `G` with `R c = c`,
  `R s = −s`, then `⟨c, G⁻¹ s⟩ = 0`, `Q = diag(½ + α, −½ + β)` with `α = ⟨c, G⁻¹ c⟩`,
  `β = ⟨s, G⁻¹ s⟩`, `B` is positive definite iff `2β < 1`, and then
  `B⁻¹ = G⁻¹ − (2/(1+2α)) (G⁻¹c)(G⁻¹c)ᵀ + (2/(1−2β)) (G⁻¹s)(G⁻¹s)ᵀ`.

No zero of `ζ` and no analytic input is used: this is linear algebra over `ℝ`. The statements are the
ones audited at the statement gate (Touchstone, 2026-11-29, Item 1).
-/

open Matrix

noncomputable section

namespace GppWoodburyPole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `U = (c, s)`: the `n × 2` matrix with columns `c` and `s`. -/
def U2 (c s : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then c i else s i

/-- `J = diag(2, −2)`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, -2]

/-- `B = G + U J Uᵀ`. -/
def B (G : Matrix n n ℝ) (c s : n → ℝ) : Matrix n n ℝ := G + U2 c s * J * (U2 c s)ᵀ

/-- `Q = J⁻¹ + Uᵀ G⁻¹ U`. -/
def Q (G : Matrix n n ℝ) (c s : n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  J⁻¹ + (U2 c s)ᵀ * G⁻¹ * U2 c s

theorem det_J : J.det = -4 := by
  simp [J, Matrix.det_fin_two]
  norm_num

theorem isUnit_det_J : IsUnit J.det := by
  rw [det_J]
  exact isUnit_iff_ne_zero.2 (by norm_num)

theorem isUnit_J : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).2 isUnit_det_J

omit [Fintype n] [DecidableEq n] in
theorem B_eq (G : Matrix n n ℝ) (c s : n → ℝ) :
    B G c s = G + (2 : ℝ) • vecMulVec c c - (2 : ℝ) • vecMulVec s s := by
  ext i j
  simp [B, U2, J, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, Matrix.transpose_apply]
  ring

/-- **Matrix determinant**: `det B = det G · det Q · det J`. -/
theorem det_B (G : Matrix n n ℝ) (c s : n → ℝ) (hG : IsUnit G.det) :
    (B G c s).det = G.det * (Q G c s).det * J.det := by
  have h1 : (B G c s).det = G.det * (1 + (U2 c s)ᵀ * G⁻¹ * (U2 c s * J)).det :=
    Matrix.det_add_mul (U2 c s * J) (U2 c s)ᵀ hG
  have h2 : 1 + (U2 c s)ᵀ * G⁻¹ * (U2 c s * J) = Q G c s * J := by
    have hJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J isUnit_det_J
    unfold Q
    rw [Matrix.add_mul, hJ, Matrix.mul_assoc _ (U2 c s) J, ← Matrix.mul_assoc]
  rw [h1, h2, Matrix.det_mul]
  ring

/-- **2a, invertibility**: `B` is invertible iff `Q` is. -/
theorem isUnit_B_iff (G : Matrix n n ℝ) (c s : n → ℝ) (hG : IsUnit G.det) :
    IsUnit (B G c s) ↔ IsUnit (Q G c s) := by
  rw [Matrix.isUnit_iff_isUnit_det (B G c s), Matrix.isUnit_iff_isUnit_det (Q G c s),
    det_B G c s hG]
  constructor
  · intro h
    exact (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 h).1).2
  · intro h
    exact (hG.mul h).mul isUnit_det_J

/-- **2a, the Woodbury inverse**: `B⁻¹ = G⁻¹ − G⁻¹ U Q⁻¹ Uᵀ G⁻¹`. -/
theorem woodbury_inv (G : Matrix n n ℝ) (c s : n → ℝ) (hG : IsUnit G)
    (hQ : IsUnit (Q G c s)) :
    (B G c s)⁻¹ = G⁻¹ - G⁻¹ * U2 c s * (Q G c s)⁻¹ * (U2 c s)ᵀ * G⁻¹ :=
  Matrix.add_mul_mul_inv_eq_sub G (U2 c s) J (U2 c s)ᵀ hG isUnit_J hQ

/-- **2a, the moment form**: for `Y : n × M`, `V = Uᵀ G⁻¹ Y`,
`Yᵀ B⁻¹ Y = Yᵀ G⁻¹ Y − Vᵀ Q⁻¹ V`. -/
theorem moment_form {m : Type*} [Fintype m] [DecidableEq m] (G : Matrix n n ℝ) (c s : n → ℝ)
    (hG : IsUnit G) (hGs : Gᵀ = G) (hQ : IsUnit (Q G c s)) (Y : Matrix n m ℝ) :
    Yᵀ * (B G c s)⁻¹ * Y = Yᵀ * G⁻¹ * Y -
      ((U2 c s)ᵀ * G⁻¹ * Y)ᵀ * (Q G c s)⁻¹ * ((U2 c s)ᵀ * G⁻¹ * Y) := by
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGs]
  rw [woodbury_inv G c s hG hQ]
  simp [Matrix.transpose_mul, hGi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

section parity

/-- The bilinear form `⟨x, M y⟩`. -/
def ip (M : Matrix n n ℝ) (x y : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ y)

omit [DecidableEq n] in
theorem ip_symm {M : Matrix n n ℝ} (hM : Mᵀ = M) (x y : n → ℝ) : ip M x y = ip M y x := by
  unfold ip
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

theorem J_inv : J⁻¹ = !![1 / 2, 0; 0, -1 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [J, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)

/-- The `2 × 2` matrix `Q`, entrywise. -/
theorem Q_eq (G : Matrix n n ℝ) (c s : n → ℝ) :
    Q G c s = !![1 / 2 + ip G⁻¹ c c, ip G⁻¹ c s; ip G⁻¹ s c, -1 / 2 + ip G⁻¹ s s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, J_inv, U2, ip, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Finset.sum_mul, mul_assoc] <;> exact Finset.sum_comm

/-- **2b, orthogonality**: the parity involution forces `⟨c, G⁻¹ s⟩ = 0`. -/
theorem cross_zero (G : Matrix n n ℝ) (c s : n → ℝ) (hG : IsUnit G) (R : Matrix n n ℝ)
    (hRR : R * R = 1) (hRt : Rᵀ * R = 1) (hcomm : R * G = G * R)
    (hc : R *ᵥ c = c) (hs : R *ᵥ s = -s) : ip G⁻¹ c s = 0 := by
  have hRs : Rᵀ = R := by
    calc Rᵀ = Rᵀ * 1 := (Matrix.mul_one _).symm
      _ = Rᵀ * (R * R) := by rw [hRR]
      _ = (Rᵀ * R) * R := (Matrix.mul_assoc _ _ _).symm
      _ = R := by rw [hRt, Matrix.one_mul]
  have hcomm' : R * G⁻¹ = G⁻¹ * R := by
    have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).1 hG)
    have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1 hG)
    calc R * G⁻¹ = (G⁻¹ * G) * (R * G⁻¹) := by rw [h1, Matrix.one_mul]
      _ = G⁻¹ * (G * R) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * (R * G) * G⁻¹ := by rw [hcomm]
      _ = G⁻¹ * R * (G * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * R := by rw [h2, Matrix.mul_one]
  have hv : c ᵥ* R = R *ᵥ c := by
    have := Matrix.vecMul_transpose R c
    rwa [hRs] at this
  have h2 : ip G⁻¹ c s = (R *ᵥ c) ⬝ᵥ (G⁻¹ *ᵥ s) := by rw [hc]; rfl
  have h3 : (R *ᵥ c) ⬝ᵥ (G⁻¹ *ᵥ s) = c ⬝ᵥ (R *ᵥ (G⁻¹ *ᵥ s)) := by
    symm
    rw [Matrix.dotProduct_mulVec c R, hv]
  have h4 : R *ᵥ (G⁻¹ *ᵥ s) = -(G⁻¹ *ᵥ s) := by
    rw [Matrix.mulVec_mulVec, hcomm', ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_neg]
  rw [h4, dotProduct_neg] at h3
  unfold ip at h2 ⊢
  linarith

omit [DecidableEq n] in
theorem quad_B (G : Matrix n n ℝ) (c s x : n → ℝ) :
    x ⬝ᵥ (B G c s *ᵥ x) = x ⬝ᵥ (G *ᵥ x) + 2 * (c ⬝ᵥ x) ^ 2 - 2 * (s ⬝ᵥ x) ^ 2 := by
  rw [B_eq]
  simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul]
  rw [dotProduct_comm x c, dotProduct_comm x s]
  ring

omit [Fintype n] [DecidableEq n] in
theorem transpose_B (G : Matrix n n ℝ) (c s : n → ℝ) (hGs : Gᵀ = G) : (B G c s)ᵀ = B G c s := by
  rw [B_eq]
  ext i j
  have := congrFun (congrFun hGs i) j
  simp only [Matrix.transpose_apply] at this
  simp [vecMulVec, this, mul_comm]

theorem mulVec_inv_mulVec (G : Matrix n n ℝ) (hG : IsUnit G) (s : n → ℝ) :
    G *ᵥ (G⁻¹ *ᵥ s) = s := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1 hG), Matrix.one_mulVec]

omit [Fintype n] [DecidableEq n] in
theorem hermitian_transpose {M : Matrix n n ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have := hM.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- **2b, positivity**: under the parity orthogonality `⟨c, G⁻¹ s⟩ = 0`, `B` is positive definite
iff `2 β < 1`, where `β = ⟨s, G⁻¹ s⟩`. -/
theorem posDef_B_iff (G : Matrix n n ℝ) (c s : n → ℝ) (hG : G.PosDef)
    (hcs : ip G⁻¹ c s = 0) : (B G c s).PosDef ↔ 2 * ip G⁻¹ s s < 1 := by
  have hGs : Gᵀ = G := hermitian_transpose hG
  have hGu : IsUnit G := hG.isUnit
  have hGi : G⁻¹.PosDef := hG.inv
  have hGis : (G⁻¹)ᵀ = G⁻¹ := hermitian_transpose hGi
  set u : n → ℝ := G⁻¹ *ᵥ s with hu
  have hGuS : G *ᵥ u = s := mulVec_inv_mulVec G hGu s
  have hβ : ip G⁻¹ s s = s ⬝ᵥ u := rfl
  have hsx : ∀ x : n → ℝ, u ⬝ᵥ (G *ᵥ x) = s ⬝ᵥ x := by
    intro x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGs, hGuS]
  constructor
  · intro hB
    by_cases hs0 : s = 0
    · subst hs0; simp [ip]
    · have hu0 : u ≠ 0 := by
        intro h; apply hs0; rw [← hGuS, h]; simp
      have hq := hB.dotProduct_mulVec_pos hu0
      rw [star_trivial, quad_B] at hq
      have h1 : u ⬝ᵥ (G *ᵥ u) = s ⬝ᵥ u := hsx u
      have h2 : c ⬝ᵥ u = 0 := hcs
      have hβpos : 0 < s ⬝ᵥ u := by
        have := hGi.dotProduct_mulVec_pos hs0
        simpa [star_trivial] using this
      rw [h1, h2] at hq
      rw [hβ]
      nlinarith
  · intro hlt
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        transpose_B G c s hGs
    · intro x hx
      rw [star_trivial, quad_B]
      have ha : 0 < x ⬝ᵥ (G *ᵥ x) := by
        have := hG.dotProduct_mulVec_pos hx
        simpa [star_trivial] using this
      by_cases hs0 : s = 0
      · subst hs0; simp
        nlinarith [sq_nonneg (c ⬝ᵥ x)]
      · have hβpos : 0 < s ⬝ᵥ u := by
          have := hGi.dotProduct_mulVec_pos hs0
          simpa [star_trivial] using this
        have hb : u ⬝ᵥ (G *ᵥ x) = s ⬝ᵥ x := hsx x
        have hxu : x ⬝ᵥ (G *ᵥ u) = s ⬝ᵥ x := by
          rw [hGuS, dotProduct_comm]
        have huu : u ⬝ᵥ (G *ᵥ u) = s ⬝ᵥ u := hsx u
        have hw := hG.posSemidef.dotProduct_mulVec_nonneg ((s ⬝ᵥ u) • x - (s ⬝ᵥ x) • u)
        simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
          sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hb, hxu, huu] at hw
        have hcs' : (s ⬝ᵥ x) ^ 2 ≤ (s ⬝ᵥ u) * (x ⬝ᵥ (G *ᵥ x)) := by
          by_contra hcon
          replace hcon := not_le.1 hcon
          nlinarith [mul_pos hβpos hβpos]
        have h1 : 0 < 1 - 2 * (s ⬝ᵥ u) := by rw [hβ] at hlt; linarith
        nlinarith [sq_nonneg (c ⬝ᵥ x), mul_pos h1 ha]

omit [DecidableEq n] in
theorem ip_nonneg {M : Matrix n n ℝ} (hM : M.PosDef) (x : n → ℝ) : 0 ≤ ip M x x := by
  have := hM.posSemidef.dotProduct_mulVec_nonneg x
  simpa [star_trivial, ip] using this

omit [Fintype n] [DecidableEq n] in
theorem U2_diag_mul (c' s' : n → ℝ) (a b : ℝ) :
    U2 c' s' * !![a, 0; 0, b] * (U2 c' s')ᵀ = a • vecMulVec c' c' + b • vecMulVec s' s' := by
  ext i j
  simp [U2, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, Matrix.transpose_apply]
  ring

/-- **2b, the explicit inverse**: if `⟨c, G⁻¹ s⟩ = 0` and `2β < 1` then
`B⁻¹ = G⁻¹ − (2/(1+2α)) (G⁻¹c)(G⁻¹c)ᵀ + (2/(1−2β)) (G⁻¹s)(G⁻¹s)ᵀ`. -/
theorem B_inv_split (G : Matrix n n ℝ) (c s : n → ℝ) (hG : G.PosDef)
    (hcs : ip G⁻¹ c s = 0) (hlt : 2 * ip G⁻¹ s s < 1) :
    (B G c s)⁻¹ = G⁻¹ - (2 / (1 + 2 * ip G⁻¹ c c)) • vecMulVec (G⁻¹ *ᵥ c) (G⁻¹ *ᵥ c)
      + (2 / (1 - 2 * ip G⁻¹ s s)) • vecMulVec (G⁻¹ *ᵥ s) (G⁻¹ *ᵥ s) := by
  have hGs : Gᵀ = G := hermitian_transpose hG
  have hGu : IsUnit G := hG.isUnit
  have hGi : G⁻¹.PosDef := hG.inv
  have hGis : (G⁻¹)ᵀ = G⁻¹ := hermitian_transpose hGi
  set α := ip G⁻¹ c c with hα
  set β := ip G⁻¹ s s with hβ
  have hα0 : 0 ≤ α := ip_nonneg hGi c
  have hsc : ip G⁻¹ s c = 0 := by rw [ip_symm hGis, hcs]
  have hp : (1 / 2 + α) ≠ 0 := by positivity
  have hq : (-1 / 2 + β) ≠ 0 := by intro h; linarith
  have hp2 : (1 + 2 * α) ≠ 0 := by positivity
  have hq2 : (-1 + 2 * β) ≠ 0 := by intro h; linarith
  have hQ : Q G c s = !![1 / 2 + α, 0; 0, -1 / 2 + β] := by
    rw [Q_eq, hcs, hsc]
  have hQinv : (Q G c s)⁻¹ = !![1 / (1 / 2 + α), 0; 0, 1 / (-1 / 2 + β)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  have hQu : IsUnit (Q G c s) := by
    rw [Matrix.isUnit_iff_isUnit_det, hQ, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero hp hq)
  have hGU : G⁻¹ * U2 c s = U2 (G⁻¹ *ᵥ c) (G⁻¹ *ᵥ s) := by
    ext i j
    fin_cases j <;> simp [U2, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hUG : (U2 c s)ᵀ * G⁻¹ = (U2 (G⁻¹ *ᵥ c) (G⁻¹ *ᵥ s))ᵀ := by
    rw [← hGU, Matrix.transpose_mul, hGis]
  have hasc : G⁻¹ * U2 c s * (Q G c s)⁻¹ * (U2 c s)ᵀ * G⁻¹ =
      (G⁻¹ * U2 c s) * (Q G c s)⁻¹ * ((U2 c s)ᵀ * G⁻¹) := by simp only [Matrix.mul_assoc]
  rw [woodbury_inv G c s hGu hQu, hasc, hGU, hUG, hQinv, U2_diag_mul]
  have e1 : 1 / (1 / 2 + α) = 2 / (1 + 2 * α) := by field_simp
  have e2 : 1 / (-1 / 2 + β) = -(2 / (1 - 2 * β)) := by
    have : (1 - 2 * β) ≠ 0 := by intro h; linarith
    field_simp
    ring
  rw [e1, e2, neg_smul]
  abel

/-- **Item 1, Claim 2, assembled** (parity split). For `G` positive definite, `R` an orthogonal
involution commuting with `G`, `R c = c`, `R s = −s`: `⟨c, G⁻¹ s⟩ = 0`, `Q` is diagonal with entries
`½ + α` and `−½ + β`, `B` is positive definite iff `2β < 1`, and in that case `B⁻¹` is the explicit
formula. No positivity of the original Weil form is claimed beyond this finite-dimensional criterion. -/
theorem parity_split (G : Matrix n n ℝ) (c s : n → ℝ) (hG : G.PosDef) (R : Matrix n n ℝ)
    (hRR : R * R = 1) (hRt : Rᵀ * R = 1) (hcomm : R * G = G * R)
    (hc : R *ᵥ c = c) (hs : R *ᵥ s = -s) :
    ip G⁻¹ c s = 0 ∧
    Q G c s = !![1 / 2 + ip G⁻¹ c c, 0; 0, -1 / 2 + ip G⁻¹ s s] ∧
    ((B G c s).PosDef ↔ 2 * ip G⁻¹ s s < 1) ∧
    (2 * ip G⁻¹ s s < 1 →
      (B G c s)⁻¹ = G⁻¹ - (2 / (1 + 2 * ip G⁻¹ c c)) • vecMulVec (G⁻¹ *ᵥ c) (G⁻¹ *ᵥ c)
        + (2 / (1 - 2 * ip G⁻¹ s s)) • vecMulVec (G⁻¹ *ᵥ s) (G⁻¹ *ᵥ s)) := by
  have hcs := cross_zero G c s hG.isUnit R hRR hRt hcomm hc hs
  have hGis : (G⁻¹)ᵀ = G⁻¹ := hermitian_transpose hG.inv
  have hsc : ip G⁻¹ s c = 0 := by rw [ip_symm hGis, hcs]
  refine ⟨hcs, ?_, posDef_B_iff G c s hG hcs, fun h => B_inv_split G c s hG hcs h⟩
  rw [Q_eq, hcs, hsc]

end parity

end GppWoodburyPole

#print axioms GppWoodburyPole.det_B
#print axioms GppWoodburyPole.isUnit_B_iff
#print axioms GppWoodburyPole.woodbury_inv
#print axioms GppWoodburyPole.moment_form
#print axioms GppWoodburyPole.cross_zero
#print axioms GppWoodburyPole.posDef_B_iff
#print axioms GppWoodburyPole.B_inv_split
#print axioms GppWoodburyPole.parity_split
