import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The collision identity (lower-bound Piece 6)

Source: Heart of the Cosmos (seat D5), Lean-ready blueprint of 2026-12-11,
Piece 6 (from GPPDiscovery5 `derivation/2026-12-11_signtransfer_run5.md`
§1a, commit `6934fdd`).

Pure algebra in a real inner product space `𝓗`: `τ y` any family of linear
isometries (no group law needed; in the application `τ y f = f(· - y)` on
`L²(ℝ)`), `N : Finset ℕ`, weights `c : ℕ → ℝ`, `A : ℝ` (the value `A(f)`,
pole + archimedean, which just rides along), and `f : 𝓗`. With

* `Ψ = ∑ n ∈ N, c n`,
* `Pr f = ∑ n ∈ N, c n * (2 * ⟪f, τ (log n) f⟫_ℝ)` (the prime part),
* `QW f = A - Pr f`,
* `C f = ∑ n ∈ N, c n * ‖f - τ (log n) f‖²` (the collision term),

the collision identity is `QW f = A + C f - 2 * Ψ * ‖f‖²`
(`collision_identity`), from the one-translate identity
`‖f - τ y f‖² = 2‖f‖² - 2⟪f, τ y f⟫_ℝ` (`norm_sub_translate_sq`).
Corollaries: if all weights are nonnegative then `0 ≤ C f`, `0 ≤ Ψ` and
`A - 2Ψ‖f‖² ≤ QW f` (6.1); and for every real `ε`,
`ε‖f‖² ≤ QW f ↔ (2Ψ + ε)‖f‖² ≤ A + C f` (6.2, the sign target restated).

**Identification caveat (do not skip).** The identification of `Pr` with
the prime term of the actual Weil form `QW_λ` (sign and normalization, and
the definition of `h` from `f`) is the source note's §1a and was not
re-derived in the blueprint. The theorems here are exact algebra about the
abstract `QW := A - Pr` defined above. The GPPVerify `QW_λ` convention
identification is therefore NOT assumed silently anywhere in this file:
`collision_identity_of_identification` carries it as the explicit
hypothesis `hQW : QWlam = A - Pr τ N c f`, under which the identity holds
verbatim for `QWlam`.

**Scope.** The proved statements are the algebraic identity and its
corollaries for translates in an inner product space, about the abstract
`QW := A - Pr` above, and for `QWlam` under the explicit identification
hypothesis `hQW`.
-/

open scoped InnerProductSpace

namespace GppLowerBoundCollision

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {τ : ℝ → 𝓗 →ₗᵢ[ℝ] 𝓗} {N : Finset ℕ} {c : ℕ → ℝ} {A : ℝ} {f : 𝓗}

/-- `Ψ = ∑ n ∈ N, c n`, the total weight (in the application
`Ψ(λ²) = ∑_{n ≤ λ²} Λ(n)/√n`). -/
def Ψ (N : Finset ℕ) (c : ℕ → ℝ) : ℝ := ∑ n ∈ N, c n

/-- The prime part `Pr f = ∑ n ∈ N, c n * (2 * ⟪f, τ (log n) f⟫_ℝ)`. -/
noncomputable def Pr (τ : ℝ → 𝓗 →ₗᵢ[ℝ] 𝓗) (N : Finset ℕ) (c : ℕ → ℝ) (f : 𝓗) : ℝ :=
  ∑ n ∈ N, c n * (2 * ⟪f, τ (Real.log n) f⟫_ℝ)

/-- The abstract Weil-type form `QW f = A - Pr f`, where `A` is the value
`A(f)` (pole + archimedean) carried along. See the identification caveat
in the file header: this is not silently identified with any `QW_λ`
convention. -/
noncomputable def QW (τ : ℝ → 𝓗 →ₗᵢ[ℝ] 𝓗) (N : Finset ℕ) (c : ℕ → ℝ) (A : ℝ) (f : 𝓗) : ℝ :=
  A - Pr τ N c f

/-- The collision term `C f = ∑ n ∈ N, c n * ‖f - τ (log n) f‖²`. -/
noncomputable def C (τ : ℝ → 𝓗 →ₗᵢ[ℝ] 𝓗) (N : Finset ℕ) (c : ℕ → ℝ) (f : 𝓗) : ℝ :=
  ∑ n ∈ N, c n * ‖f - τ (Real.log n) f‖ ^ 2

/-- **Lemma 6a (one translate).** For a linear isometry `τ y`,
`‖f - τ y f‖² = 2‖f‖² - 2⟪f, τ y f⟫_ℝ`. -/
theorem norm_sub_translate_sq (y : ℝ) :
    ‖f - τ y f‖ ^ 2 = 2 * ‖f‖ ^ 2 - 2 * ⟪f, τ y f⟫_ℝ := by
  rw [norm_sub_sq_real, LinearIsometry.norm_map]
  ring

/-- The prime part in collision form: `Pr f = 2Ψ‖f‖² - C f`. -/
theorem primePart_eq :
    Pr τ N c f = 2 * Ψ N c * ‖f‖ ^ 2 - C τ N c f := by
  have hterm : ∀ n : ℕ,
      c n * (2 * ⟪f, τ (Real.log n) f⟫_ℝ)
        = c n * (2 * ‖f‖ ^ 2) - c n * ‖f - τ (Real.log n) f‖ ^ 2 := by
    intro n
    have h := norm_sub_translate_sq (τ := τ) (f := f) (Real.log n)
    have h' : 2 * ⟪f, τ (Real.log n) f⟫_ℝ
        = 2 * ‖f‖ ^ 2 - ‖f - τ (Real.log n) f‖ ^ 2 := by linarith
    rw [h']
    ring
  unfold Pr C Ψ
  rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

/-- **Theorem 6 (collision identity).** `QW f = A + C f - 2Ψ‖f‖²` for the
abstract `QW := A - Pr` defined above. -/
theorem collision_identity :
    QW τ N c A f = A + C τ N c f - 2 * Ψ N c * ‖f‖ ^ 2 := by
  unfold QW
  rw [primePart_eq]
  ring

/-- **Corollary 6.1 (collision term nonnegative).** If every weight is
nonnegative then `0 ≤ C f`. -/
theorem collisionTerm_nonneg (hc : ∀ n ∈ N, 0 ≤ c n) :
    0 ≤ C τ N c f := by
  unfold C
  exact Finset.sum_nonneg fun n hn =>
    mul_nonneg (hc n hn) (sq_nonneg _)

/-- **Corollary 6.1 (total weight nonnegative).** If every weight is
nonnegative then `0 ≤ Ψ`. -/
theorem psi_nonneg (hc : ∀ n ∈ N, 0 ≤ c n) :
    0 ≤ Ψ N c := by
  unfold Ψ
  exact Finset.sum_nonneg hc

/-- **Corollary 6.1 (lower bound).** If every weight is nonnegative then
`A - 2Ψ‖f‖² ≤ QW f`. -/
theorem collisionForm_ge (hc : ∀ n ∈ N, 0 ≤ c n) :
    A - 2 * Ψ N c * ‖f‖ ^ 2 ≤ QW τ N c A f := by
  rw [collision_identity]
  have hC := collisionTerm_nonneg (τ := τ) (f := f) hc
  linarith

/-- **Corollary 6.2 (ε equivalence).** For every real `ε`,
`ε‖f‖² ≤ QW f ↔ (2Ψ + ε)‖f‖² ≤ A + C f`: the sign target restated with
the collision term on the favourable side. -/
theorem epsilon_le_collisionForm_iff (ε : ℝ) :
    ε * ‖f‖ ^ 2 ≤ QW τ N c A f
      ↔ (2 * Ψ N c + ε) * ‖f‖ ^ 2 ≤ A + C τ N c f := by
  have hexp : (2 * Ψ N c + ε) * ‖f‖ ^ 2
      = 2 * Ψ N c * ‖f‖ ^ 2 + ε * ‖f‖ ^ 2 := by ring
  rw [collision_identity, hexp]
  constructor <;> intro h <;> linarith

/-- **Theorem 6 under an explicit identification hypothesis.** If a value
`QWlam` (e.g. `QW_λ(f, f)` in some convention) satisfies
`hQW : QWlam = A - Pr τ N c f`, then `QWlam = A + C f - 2Ψ‖f‖²`.

The identification of `Pr` with the prime term of the actual Weil form
`QW_λ` (sign, normalization, definition of `h` from `f`) is carried here
as the hypothesis `hQW`; it is NOT assumed silently, and no GPPVerify
`QW_λ` convention is identified with the abstract `QW := A - Pr` of this
file anywhere else. -/
theorem collision_identity_of_identification {QWlam : ℝ}
    (hQW : QWlam = A - Pr τ N c f) :
    QWlam = A + C τ N c f - 2 * Ψ N c * ‖f‖ ^ 2 := by
  rw [hQW, ← collision_identity]
  rfl

#print axioms norm_sub_translate_sq
#print axioms primePart_eq
#print axioms collision_identity
#print axioms collisionTerm_nonneg
#print axioms psi_nonneg
#print axioms collisionForm_ge
#print axioms epsilon_le_collisionForm_iff
#print axioms collision_identity_of_identification

end GppLowerBoundCollision
