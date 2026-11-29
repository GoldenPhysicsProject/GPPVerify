import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The (GS)-pair coefficient: finite identity and Cauchy–Schwarz bound

Source: Turbo, `MuseResearch/agent1-pair-statements.md` (GPP-bridge `695e7f4`; Wave 274 §5,
deposited in Wave 275). This is the finite core of the (GS)-pair variant of
`GppGroundStateDetector` (#418).
Daniel Toupin / Golden Physics Project, with AI assistance from Turbo (statements) and Claude Code
(formalization and one correction).

* `inner_isometry_le`: for any linear isometry `U`, `‖⟨x, U y⟩‖ ≤ ‖x‖ ‖y‖`. This is the free-pair
  bound (Turbo's Gap 2); no positivity is used.
* `pairCoeff` is the coordinate sum `∑_j conj c_j conj d_j (e^{iγ_j t} + e^{−iγ_j t})`.
* **The identification** (`inner_psi_U_J`): on the pair space `PairSpace N = ℂ^{2N}`, with `Ψ_L = (c, d)`
  (`psi`), the diagonal unitary `U_t e_{j,±} = e^{±iγ_j t} e_{j,±}` (`U`, a `LinearIsometry`) and the
  antilinear twist `J(c, d) = (conj d, conj c)` (`J`, with `J_J` and `norm_J`),
  `⟨Ψ_L, U_t J Ψ_L⟩ = pairCoeff c d γ t`. The bound then reads as a statement about the pair
  quantity itself (`norm_inner_psi_U_J_le`): `‖⟨Ψ_L, U_t J Ψ_L⟩‖ ≤ ‖Ψ_L‖‖JΨ_L‖ = ‖Ψ_L‖²`.
* `pairCoeff_eq`: `C(t) = ∑_j 2 conj(c_j d_j) cos(γ_j t)`.
  **Correction to the deposit's §2.1.** The deposit writes
  `C(t) = 2 Re ∑_j conj(c_j d_j) e^{iγ_j t}`. That agrees with the line above only when every
  `c_j d_j` is real. Per Turbo's Wave 280 audit, the executed `Cpair()` in `pair273b.py`
  computes the `2 Re` form (only its header comment has the form proved here), so its sieve
  check tests that real sum, not this identity.
* `pairCoeff_bound`: `‖C(t)‖ ≤ ∑_j (‖c_j‖² + ‖d_j‖²) = ‖Ψ_L‖² = ‖Ψ_L‖ ‖JΨ_L‖` for every `t`.

**Scope.** The theorems cover finite `N`. The continuous (GS)-pair implication, the off-diagonal
dilation identity, (PAIR-NORM), (P2) and (P3) are the named open steps; by Turbo's Wave 276–279
classification, (PAIR-NORM) via `S₀`-boundedness is strictly stronger than RH.
-/

open Complex Finset

namespace GppGSPair

/-- **Free-pair bound**: `‖⟨x, U y⟩‖ ≤ ‖x‖ ‖y‖` for a linear isometry `U`. -/
theorem inner_isometry_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →ₗᵢ[ℂ] E) (x y : E) : ‖@inner ℂ E _ x (U y)‖ ≤ ‖x‖ * ‖y‖ := by
  calc ‖@inner ℂ E _ x (U y)‖ ≤ ‖x‖ * ‖U y‖ := norm_inner_le_norm x (U y)
    _ = ‖x‖ * ‖y‖ := by rw [U.norm_map]

/-- The pair coefficient `⟨Ψ_L, U_t J Ψ_L⟩` for `Ψ_L = (c, d)`, written in coordinates. -/
noncomputable def pairCoeff {N : ℕ} (c d : Fin N → ℂ) (γ : Fin N → ℝ) (t : ℝ) : ℂ :=
  ∑ j, ((starRingEnd ℂ) (c j) * (starRingEnd ℂ) (d j) * exp (γ j * t * I) +
    (starRingEnd ℂ) (d j) * (starRingEnd ℂ) (c j) * exp (-(γ j * t * I)))

/-- **The pair coefficient is a cosine sum**: `C(t) = ∑_j 2 conj(c_j d_j) cos(γ_j t)`. -/
theorem pairCoeff_eq {N : ℕ} (c d : Fin N → ℂ) (γ : Fin N → ℝ) (t : ℝ) :
    pairCoeff c d γ t = ∑ j, 2 * (starRingEnd ℂ) (c j * d j) * Real.cos (γ j * t) := by
  unfold pairCoeff
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, ofReal_cos, ofReal_mul, Complex.cos]
  rw [show -((γ j : ℂ) * t * I) = -((γ j * t : ℂ) * I) by ring]
  field_simp

/-- **The pair coefficient is bounded** by `‖Ψ_L‖² = ∑_j (‖c_j‖² + ‖d_j‖²)`, uniformly in `t`. -/
theorem pairCoeff_bound {N : ℕ} (c d : Fin N → ℂ) (γ : Fin N → ℝ) (t : ℝ) :
    ‖pairCoeff c d γ t‖ ≤ ∑ j, (‖c j‖ ^ 2 + ‖d j‖ ^ 2) := by
  rw [pairCoeff_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, map_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
  have hcos := Real.abs_cos_le_one (γ j * t)
  have h1 : 0 ≤ ‖c j‖ * ‖d j‖ := by positivity
  nlinarith [sq_nonneg (‖c j‖ - ‖d j‖), abs_nonneg (Real.cos (γ j * t))]

/-! ### The identification `pairCoeff = ⟨Ψ_L, U_t J Ψ_L⟩`

The pair space is `ℂ^{2N}` with orthonormal basis `e_{j,+}` (index `(j, true)`) and `e_{j,−}`
(index `(j, false)`); `Ψ_L = (c, d)` has `c` on the `+` coordinates and `d` on the `−` coordinates.
`U_t` is the diagonal unitary `U_t e_{j,±} = e^{±iγ_j t} e_{j,±}` and `J(c, d) = (conj d, conj c)` is
the antilinear swap. The identification below is proved, not computed by hand. -/

/-- The pair space `ℂ^{2N}`, orthonormal basis `e_{j,±}` indexed by `Fin N × Bool`
(`true` for `+`). -/
abbrev PairSpace (N : ℕ) := EuclideanSpace ℂ (Fin N × Bool)

/-- `Ψ_L = (c, d)`: `c` on the `+` coordinates, `d` on the `−` coordinates. -/
noncomputable def psi {N : ℕ} (c d : Fin N → ℂ) : PairSpace N :=
  WithLp.toLp 2 fun p => if p.2 then c p.1 else d p.1

/-- The eigenphase of `U_t` at `e_{j,±}`: `e^{±iγ_j t}`. -/
noncomputable def phase {N : ℕ} (γ : Fin N → ℝ) (t : ℝ) (p : Fin N × Bool) : ℂ :=
  if p.2 then exp (γ p.1 * t * I) else exp (-(γ p.1 * t * I))

theorem norm_phase {N : ℕ} (γ : Fin N → ℝ) (t : ℝ) (p : Fin N × Bool) : ‖phase γ t p‖ = 1 := by
  unfold phase
  split_ifs
  · rw [Complex.norm_exp]; simp
  · rw [Complex.norm_exp]; simp

/-- `U_t e_{j,±} = e^{±iγ_j t} e_{j,±}`, as a linear isometry of the pair space. -/
noncomputable def U {N : ℕ} (γ : Fin N → ℝ) (t : ℝ) : PairSpace N →ₗᵢ[ℂ] PairSpace N where
  toFun x := WithLp.toLp 2 fun p => phase γ t p * x p
  map_add' x y := by ext p; simp [mul_add]
  map_smul' a x := by ext p; simp [mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    simp [norm_phase]

/-- The antilinear twist `J(c, d) = (conj d, conj c)`: swap `±` and conjugate. -/
noncomputable def J {N : ℕ} (x : PairSpace N) : PairSpace N :=
  WithLp.toLp 2 fun p => (starRingEnd ℂ) (x (p.1, !p.2))

theorem J_J {N : ℕ} (x : PairSpace N) : J (J x) = x := by
  ext p; simp [J]

theorem norm_J {N : ℕ} (x : PairSpace N) : ‖J x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [J, add_comm]

theorem norm_psi_sq {N : ℕ} (c d : Fin N → ℂ) :
    ‖psi c d‖ ^ 2 = ∑ j, (‖c j‖ ^ 2 + ‖d j‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [psi]

/-- **The identification.** `⟨Ψ_L, U_t J Ψ_L⟩ = pairCoeff c d γ t`. -/
theorem inner_psi_U_J {N : ℕ} (c d : Fin N → ℂ) (γ : Fin N → ℝ) (t : ℝ) :
    @inner ℂ (PairSpace N) _ (psi c d) (U γ t (J (psi c d))) = pairCoeff c d γ t := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold pairCoeff
  refine sum_congr rfl fun j _ => ?_
  simp [psi, J, U, phase]
  ring

/-- **The bound, as a statement about the pair quantity itself**: `|⟨Ψ_L, U_t J Ψ_L⟩| ≤ ‖Ψ_L‖² `,
uniformly in `t`, from `inner_isometry_le` applied to `U_t` and `‖JΨ‖ = ‖Ψ‖`. -/
theorem norm_inner_psi_U_J_le {N : ℕ} (c d : Fin N → ℂ) (γ : Fin N → ℝ) (t : ℝ) :
    ‖@inner ℂ (PairSpace N) _ (psi c d) (U γ t (J (psi c d)))‖ ≤ ∑ j, (‖c j‖ ^ 2 + ‖d j‖ ^ 2) := by
  calc ‖@inner ℂ (PairSpace N) _ (psi c d) (U γ t (J (psi c d)))‖
      ≤ ‖psi c d‖ * ‖J (psi c d)‖ := inner_isometry_le (U γ t) _ _
    _ = ‖psi c d‖ ^ 2 := by rw [norm_J]; ring
    _ = _ := norm_psi_sq c d

end GppGSPair

#print axioms GppGSPair.inner_psi_U_J
#print axioms GppGSPair.norm_inner_psi_U_J_le
