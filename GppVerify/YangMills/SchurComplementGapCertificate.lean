import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Schur-complement gap certificate (YM continuum lane, Y6a)

The existing `GppVerify.RiemannHypothesis.SchurGapTransfer` proves the exact
positive-semidefinite equivalence for a block matrix with a positive-definite
bulk block. This module proves the quantitative certificate form queued as Y6a
in `ym-continuum-lane5-queue-2026-12-17.md`: with the block operator written as

`H = [[A, B], [Bᵀ, D]]`,

if the eliminated block satisfies `D ≥ d > 0` in quadratic form, the coupling
satisfies the operator-norm bound `|x ⬝ᵥ B *ᵥ y| ≤ b √(x ⬝ᵥ x) √(y ⬝ᵥ y)`,
and the Schur complement `S = A - B D⁻¹ Bᵀ` satisfies `S ≥ s ≥ 0` in quadratic
form, then

`H ≥ min(s, d) / (1 + b / d)²`

in quadratic form. The constant `(1 + b / d)⁻²` is the one from the congruence
`H = L diag(S, D) Lᵀ`, `L = [[I, B D⁻¹], [0, I]]`, `‖L⁻¹‖ ≤ 1 + b / d`; the
proof below is the same estimate read on vectors, with
`w = D⁻¹ Bᵀ x` bounded by `√(w ⬝ᵥ w) ≤ (b / d) √(x ⬝ᵥ x)` from `D ≥ d` and
the coupling bound. No spectral theorem and no operator-norm API are used:
every hypothesis is a quadratic-form inequality, so rational or interval
bounds on `s, d, b` feed the certificate directly
(`schur_certificate_of_bounds`).

Controls, as queued:

* `hidden_mode_truncation_control`: `diag(1/2, 999/1000)` — the visible
  (truncated) entry is `1/2`, but the quadratic form is not bounded by `1/2`;
  a truncation certificate without a tail bound certifies nothing.
* `hidden_small_mode_control`: `diag(1, 1/1000)` — with `A = 1`, `B = 0`,
  `S = 1` the certificate constant would be `1` if the eliminated block
  satisfied `D ≥ 1`; it does not, and the conclusion fails. The `d`
  hypothesis is load-bearing.
* `nonnormal_control`: `[[1, 0], [10, 1]]` — same `A = D = 1`, `B = 0`,
  `S = 1`, `s = d = 1`, `b = 0` data as the identity, but the lower-left block
  is `10`, not `Bᵀ = 0`, and the certified bound `1` fails. Self-adjointness
  of the block form (lower block `= Bᵀ`, `D` symmetric) is load-bearing; the
  theorem does not apply to non-self-adjoint `H`.

## Scope

Finite-dimensional real matrices. The complex case has the same proof with
`Bᴴ` in place of `Bᵀ`; it is not stated here. Nothing here is a continuum or
uniform-in-volume statement: this is the finite certificate that a truncation
argument would feed, together with the tail bound it still owes.
-/

open Matrix

namespace GppSchurComplementGapCertificate

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The quadratic form `v ⬝ᵥ v`, i.e. `‖v‖²` for the standard inner product. -/
def qform {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := v ⬝ᵥ v

theorem qform_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ qform v := by
  unfold qform dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem qform_eq_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    qform v = ∑ i, v i ^ 2 := by
  simp [qform, dotProduct, pow_two]

omit [DecidableEq m] in
/-- Cauchy–Schwarz for the standard dot product, in `qform` notation. -/
theorem abs_dotProduct_le (v w : m → ℝ) :
    |v ⬝ᵥ w| ≤ Real.sqrt (qform v) * Real.sqrt (qform w) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  rw [← qform_eq_sum_sq v, ← qform_eq_sum_sq w] at h
  have hdot : v ⬝ᵥ w = ∑ i, v i * w i := rfl
  rw [hdot]
  calc |∑ i, v i * w i| = Real.sqrt ((∑ i, v i * w i) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (qform v * qform w) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (qform v) * Real.sqrt (qform w) :=
        Real.sqrt_mul (qform_nonneg v) _

omit [DecidableEq m] [DecidableEq n] in
/-- Transposing the coupling moves it to the other side of the dot product. -/
theorem dotProduct_transpose_mulVec (B : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    y ⬝ᵥ Bᵀ *ᵥ x = x ⬝ᵥ B *ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

omit [DecidableEq n] in
/-- A symmetric matrix is self-adjoint for the dot product. -/
theorem dotProduct_symm_mulVec {D : Matrix n n ℝ} (hD : Dᵀ = D) (v w : n → ℝ) :
    v ⬝ᵥ D *ᵥ w = w ⬝ᵥ D *ᵥ v := by
  have h := dotProduct_transpose_mulVec D w v
  rw [hD] at h
  exact h

omit [DecidableEq m] in
/-- **The congruence identity.** With `w = D⁻¹ Bᵀ x` and `v = y + w`,
`⟨(x, y), H (x, y)⟩ = ⟨x, S x⟩ + ⟨v, D v⟩` for
`H = [[A, B], [Bᵀ, D]]` and `S = A - B D⁻¹ Bᵀ`. Only `D` symmetric and
invertible are used; `A` needs no symmetry for the identity on vectors. -/
theorem schur_quadratic_identity (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible D] (hD : Dᵀ = D) (x : m → ℝ) (y : n → ℝ) :
    (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ Sum.elim x y) =
      x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) +
        (y + D⁻¹ *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (D *ᵥ (y + D⁻¹ *ᵥ (Bᵀ *ᵥ x))) := by
  set w : n → ℝ := D⁻¹ *ᵥ (Bᵀ *ᵥ x) with hw
  have hDw : D *ᵥ w = Bᵀ *ᵥ x := by
    rw [hw, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]
  have hBw : (B * D⁻¹ * Bᵀ) *ᵥ x = B *ᵥ w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hw]
  have hcross : y ⬝ᵥ Bᵀ *ᵥ x = x ⬝ᵥ B *ᵥ y := dotProduct_transpose_mulVec B x y
  have hwB : w ⬝ᵥ Bᵀ *ᵥ x = x ⬝ᵥ B *ᵥ w := dotProduct_transpose_mulVec B x w
  have hwD : w ⬝ᵥ D *ᵥ y = x ⬝ᵥ B *ᵥ y := by
    rw [dotProduct_symm_mulVec hD w y, hDw, hcross]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hform : (Sum.elim x y) ⬝ᵥ
        Sum.elim (A *ᵥ x + B *ᵥ y) (Bᵀ *ᵥ x + D *ᵥ y) =
      x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ y) + (y ⬝ᵥ (Bᵀ *ᵥ x) + y ⬝ᵥ (D *ᵥ y)) := by
    simp [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib, mul_add]
  rw [hform, hcross]
  have hS : x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ w) := by
    rw [sub_mulVec, hBw, dotProduct_sub]
  have hV : (y + w) ⬝ᵥ (D *ᵥ (y + w)) =
      y ⬝ᵥ (D *ᵥ y) + x ⬝ᵥ (B *ᵥ y) + x ⬝ᵥ (B *ᵥ y) + x ⬝ᵥ (B *ᵥ w) := by
    rw [mulVec_add, hDw, add_dotProduct, dotProduct_add, dotProduct_add, hwD, hwB, hcross]
    ring
  rw [hS, hV]
  ring

omit [DecidableEq m] in
/-- **Y6a: the Schur-complement gap certificate.** If `D ≥ d > 0` and
`S = A - B D⁻¹ Bᵀ ≥ s ≥ 0` in quadratic form and the coupling obeys
`|x ⬝ᵥ B *ᵥ y| ≤ b √(x ⬝ᵥ x) √(y ⬝ᵥ y)` with `b ≥ 0`, then
`H = [[A, B], [Bᵀ, D]]` obeys
`⟨(x, y), H (x, y)⟩ ≥ (min s d / (1 + b / d)²) · (x ⬝ᵥ x + y ⬝ᵥ y)`.
The constant `(1 + b / d)⁻²` is exact as stated in the queue. -/
theorem schur_gap_certificate (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible D] (hDsymm : Dᵀ = D)
    {s d b : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 ≤ b)
    (hD : ∀ y : n → ℝ, d * qform y ≤ y ⬝ᵥ D *ᵥ y)
    (hS : ∀ x : m → ℝ, s * qform x ≤ x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x))
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      |x ⬝ᵥ B *ᵥ y| ≤ b * Real.sqrt (qform x) * Real.sqrt (qform y))
    (x : m → ℝ) (y : n → ℝ) :
    (min s d / (1 + b / d) ^ 2) * (qform x + qform y) ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ Sum.elim x y) := by
  set w : n → ℝ := D⁻¹ *ᵥ (Bᵀ *ᵥ x) with hw
  set v : n → ℝ := y + w with hv
  have hDw : D *ᵥ w = Bᵀ *ᵥ x := by
    rw [hw, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]
  -- The eliminated component is controlled by the coupling ratio `b / d`.
  have hX : 0 ≤ Real.sqrt (qform x) := Real.sqrt_nonneg _
  have hW : 0 ≤ Real.sqrt (qform w) := Real.sqrt_nonneg _
  have hV : 0 ≤ Real.sqrt (qform v) := Real.sqrt_nonneg _
  have hwbound : Real.sqrt (qform w) ≤ (b / d) * Real.sqrt (qform x) := by
    have h1 : d * qform w ≤ b * Real.sqrt (qform x) * Real.sqrt (qform w) := by
      calc d * qform w ≤ w ⬝ᵥ D *ᵥ w := hD w
        _ = x ⬝ᵥ B *ᵥ w := by rw [hDw]; exact dotProduct_transpose_mulVec B x w
        _ ≤ |x ⬝ᵥ B *ᵥ w| := le_abs_self _
        _ ≤ b * Real.sqrt (qform x) * Real.sqrt (qform w) := hB x w
    by_cases hW0 : Real.sqrt (qform w) = 0
    · rw [hW0]
      positivity
    · have hWpos : 0 < Real.sqrt (qform w) := lt_of_le_of_ne hW (Ne.symm hW0)
      have hsq : qform w = Real.sqrt (qform w) ^ 2 :=
        (Real.sq_sqrt (qform_nonneg w)).symm
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      by_contra hgt
      have hgt : b * Real.sqrt (qform x) < Real.sqrt (qform w) * d := lt_of_not_ge hgt
      have hprod : b * Real.sqrt (qform x) * Real.sqrt (qform w) <
          d * qform w := by
        rw [hsq]
        have := mul_lt_mul_of_pos_right hgt hWpos
        nlinarith [this]
      linarith
  -- `y = v - w`, so `qform y ≤ (√(qform v) + (b / d) √(qform x))²`.
  have hybound : qform y ≤ (Real.sqrt (qform v) + (b / d) * Real.sqrt (qform x)) ^ 2 := by
    have hyv : y = v - w := by rw [hv]; abel
    have hexp : qform y = qform v - 2 * (v ⬝ᵥ w) + qform w := by
      rw [hyv]
      simp only [qform, sub_dotProduct, dotProduct_sub, dotProduct_comm w v]
      ring
    have hcs := abs_dotProduct_le v w
    have hsqv : qform v = Real.sqrt (qform v) ^ 2 := (Real.sq_sqrt (qform_nonneg v)).symm
    have hsqw : qform w = Real.sqrt (qform w) ^ 2 := (Real.sq_sqrt (qform_nonneg w)).symm
    have ht : 0 ≤ b / d := by positivity
    have htX : 0 ≤ (b / d) * Real.sqrt (qform x) := mul_nonneg ht hX
    nlinarith [neg_abs_le (v ⬝ᵥ w), hcs, hwbound, hV, hW, hX, ht,
      mul_nonneg (sub_nonneg.mpr hwbound)
        (show (0:ℝ) ≤ (b / d) * Real.sqrt (qform x) + Real.sqrt (qform w) +
          2 * Real.sqrt (qform v) by linarith [htX, hW, hV])]
  -- Assemble: form `≥ min s d · (qform x + qform v)` and the norm comparison.
  have hform : min s d * (qform x + qform v) ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ Sum.elim x y) := by
    rw [schur_quadratic_identity A B D hDsymm x y]
    have h1 : min s d * qform x ≤ x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left s d) (qform_nonneg x)) (hS x)
    have h2 : min s d * qform v ≤ v ⬝ᵥ D *ᵥ v :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right s d) (qform_nonneg v)) (hD v)
    have hv' : (y + D⁻¹ *ᵥ (Bᵀ *ᵥ x)) = v := rfl
    rw [hv']
    linarith [h1, h2, mul_add (min s d) (qform x) (qform v)]
  have hnorm : qform x + qform y ≤ (1 + b / d) ^ 2 * (qform x + qform v) := by
    have ht : 0 ≤ b / d := by positivity
    have hsqx : qform x = Real.sqrt (qform x) ^ 2 := (Real.sq_sqrt (qform_nonneg x)).symm
    have hsqv : qform v = Real.sqrt (qform v) ^ 2 := (Real.sq_sqrt (qform_nonneg v)).symm
    nlinarith [hybound, hsqx, hsqv, ht, hX, hV,
      mul_nonneg ht (sq_nonneg (Real.sqrt (qform x) - Real.sqrt (qform v))),
      mul_nonneg ht (sq_nonneg (Real.sqrt (qform v)))]
  have hmin : 0 ≤ min s d := le_min hs hd.le
  have hden : (0:ℝ) < (1 + b / d) ^ 2 := by positivity
  calc (min s d / (1 + b / d) ^ 2) * (qform x + qform y)
      ≤ (min s d / (1 + b / d) ^ 2) * ((1 + b / d) ^ 2 * (qform x + qform v)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = min s d * (qform x + qform v) := by field_simp
    _ ≤ (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ Sum.elim x y) := hform

omit [DecidableEq m] in
/-- **Certificate from bounds.** Rational/interval bounds `s₀ ≤ s`,
`0 < d₀ ≤ d`, `b ≤ b₀` (with `0 ≤ s₀`, `0 ≤ b`) give the explicit lower bound
`min s₀ d₀ / (1 + b₀ / d₀)²` on the quadratic form of `H`. -/
theorem schur_certificate_of_bounds (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible D] (hDsymm : Dᵀ = D)
    {s d b s₀ d₀ b₀ : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 ≤ b)
    (hs₀ : 0 ≤ s₀) (hd₀ : 0 < d₀) (hs₀s : s₀ ≤ s) (hd₀d : d₀ ≤ d) (hbb₀ : b ≤ b₀)
    (hD : ∀ y : n → ℝ, d * qform y ≤ y ⬝ᵥ D *ᵥ y)
    (hS : ∀ x : m → ℝ, s * qform x ≤ x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x))
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      |x ⬝ᵥ B *ᵥ y| ≤ b * Real.sqrt (qform x) * Real.sqrt (qform y))
    (x : m → ℝ) (y : n → ℝ) :
    (min s₀ d₀ / (1 + b₀ / d₀) ^ 2) * (qform x + qform y) ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ Sum.elim x y) := by
  have hcert := schur_gap_certificate A B D hDsymm hs hd hb hD hS hB x y
  refine le_trans ?_ hcert
  have hmin : min s₀ d₀ ≤ min s d := min_le_min hs₀s hd₀d
  have hb₀ : 0 ≤ b₀ := le_trans hb hbb₀
  have hratio : b / d ≤ b₀ / d₀ := by
    apply le_trans (b := b₀ / d)
    · exact div_le_div_of_nonneg_right hbb₀ hd.le
    · exact div_le_div_of_nonneg_left hb₀ hd₀ hd₀d
  have hden : (1 + b / d) ^ 2 ≤ (1 + b₀ / d₀) ^ 2 := by
    have h1 : (0:ℝ) ≤ b / d := by positivity
    have h2 : (0:ℝ) ≤ b₀ / d₀ := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio)
      (show (0:ℝ) ≤ 2 + b / d + b₀ / d₀ by linarith)]
  have hbound : min s₀ d₀ / (1 + b₀ / d₀) ^ 2 ≤ min s d / (1 + b / d) ^ 2 := by
    have hmin₀ : 0 ≤ min s₀ d₀ := le_min hs₀ hd₀.le
    have hdenpos : (0:ℝ) < (1 + b / d) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hdenpos]
    nlinarith [mul_le_mul hmin hden hdenpos.le (le_trans hmin₀ hmin)]
  exact mul_le_mul_of_nonneg_right hbound
    (add_nonneg (qform_nonneg x) (qform_nonneg y))

/-- **Positive-semidefinite form.** With `A` and `D` Hermitian (symmetric over
`ℝ`), the certificate says `H - (min s d / (1 + b / d)²) • I` is positive
semidefinite: the spectrum of `H` lies above the certified constant. -/
theorem schur_gap_certificate_posSemidef (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible D] (hA : A.IsHermitian) (hDh : D.IsHermitian)
    {s d b : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 ≤ b)
    (hD : ∀ y : n → ℝ, d * qform y ≤ y ⬝ᵥ D *ᵥ y)
    (hS : ∀ x : m → ℝ, s * qform x ≤ x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x))
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      |x ⬝ᵥ B *ᵥ y| ≤ b * Real.sqrt (qform x) * Real.sqrt (qform y)) :
    (fromBlocks A B Bᵀ D - (min s d / (1 + b / d) ^ 2) • 1).PosSemidef := by
  have hDsymm : Dᵀ = D := by
    ext i j
    have hij := congrFun (congrFun hDh.eq j) i
    simp only [conjTranspose, transpose_apply, Matrix.map_apply, star_trivial] at hij
    exact hij.symm
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub
    · exact IsHermitian.fromBlocks hA (by
          ext i j
          simp [conjTranspose]) hDh
    · exact isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial _))
  · intro z
    set x : m → ℝ := z ∘ Sum.inl with hx
    set y : n → ℝ := z ∘ Sum.inr with hy
    have hz : z = Sum.elim x y := by
      funext i
      cases i <;> simp [x, y]
    have hcert := schur_gap_certificate A B D hDsymm hs hd hb hD hS hB x y
    have hq : qform z = qform x + qform y := by
      simp [qform, dotProduct, Fintype.sum_sum_type, x, y]
    have hstar : star z = z := by funext i; simp
    rw [hstar, sub_mulVec, dotProduct_sub]
    have hsmul : z ⬝ᵥ ((min s d / (1 + b / d) ^ 2) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ)) *ᵥ z =
        (min s d / (1 + b / d) ^ 2) * qform z := by
      rw [smul_mulVec, one_mulVec, dotProduct_smul]
      simp [qform, smul_eq_mul]
    rw [hsmul, hq]
    rw [← hz] at hcert
    linarith [hcert]

/-! ## Controls -/

/-- **Hidden-mode control.** The truncated (visible) entry of
`diag(1/2, 999/1000)` is `1/2`, but its quadratic form is not bounded by
`1/2`: the `999/1000` mode sits in the tail. A truncation-only gap
certificate without a tail bound certifies nothing. -/
theorem hidden_mode_truncation_control :
    (Matrix.of ![![(1/2 : ℝ), 0], ![0, 999/1000]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 2 ∧
    ¬ ∀ v : Fin 2 → ℝ,
      v ⬝ᵥ (Matrix.of ![![(1/2 : ℝ), 0], ![0, 999/1000]] *ᵥ v) ≤ (1 / 2) * qform v := by
  constructor
  · norm_num
  · intro h
    have h2 := h ![0, 1]
    norm_num [qform, dotProduct, mulVec, Fin.sum_univ_two] at h2

/-- **Hidden small mode: the `d` hypothesis is load-bearing.** For
`diag(1, 1/1000)` the data `A = 1`, `B = 0`, `S = 1`, `s = 1`, `b = 0` would
certify the bound `1` if the eliminated block satisfied `D ≥ d = 1`. It does
not, and the bound fails. -/
theorem hidden_small_mode_control :
    ¬ ∀ v : Fin 2 → ℝ,
      (1 : ℝ) * qform v ≤
        v ⬝ᵥ (Matrix.of ![![(1 : ℝ), 0], ![0, 1/1000]] *ᵥ v) := by
  intro h
  have h2 := h ![0, 1]
  norm_num [qform, dotProduct, mulVec, Fin.sum_univ_two] at h2

/-- **Non-normal control.** `[[1, 0], [10, 1]]` has the same
`A = D = 1`, `B = 0`, `S = 1`, `s = d = 1`, `b = 0` data as the identity, for
which the certificate constant is `1`; but the lower-left block is `10`, not
`Bᵀ = 0`, and the bound `1` fails. The certificate is a self-adjoint
statement and does not apply to non-self-adjoint block operators. -/
theorem nonnormal_control :
    ¬ ∀ v : Fin 2 → ℝ,
      (1 : ℝ) * qform v ≤
        v ⬝ᵥ (Matrix.of ![![(1 : ℝ), 0], ![10, 1]] *ᵥ v) := by
  intro h
  have h2 := h ![1, -1]
  norm_num [qform, dotProduct, mulVec, Fin.sum_univ_two] at h2

end GppSchurComplementGapCertificate
