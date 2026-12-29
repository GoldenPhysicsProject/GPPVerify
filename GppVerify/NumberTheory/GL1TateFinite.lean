/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.LocalTateEvaluations
import Mathlib.Tactic

/-!
# GL(1) Tate dictionary: parameter, temperedness, shadow

This module attaches to `LocalTateEvaluations`, which evaluates the
unramified local zeta integral at a prime as the geometric series
`Σ_k (p^{-s})^k = (1 - p^{-s})⁻¹` for `Re s > 0`
(`LocalTate.Finite.finite_evaluation`), and to the global Tate
modules (`TateGlobalZeta`, `TateGlobalFE`). What is added here is the
GL(1) Langlands dictionary at exact scope, not another evaluation:

* an unramified parameter `α` has local factor
  `L_p(s) = (1 - α p^{-s})⁻¹`, the geometric series converging for
  `Re s > 0` when `α` is tempered;
* the contragredient parameter is `α⁻¹`, exchanged with `α` by the
  functional equation — the Weyl/shadow involution, the same
  involution as `s ↦ 1 - s`;
* the tempered/unitary locus is `|α| = 1`, where `α⁻¹ = ᾱ`, so the
  dual parameter is the conjugate parameter and neither side is
  privileged;
* the self-dual fixed locus of the shadow is `α = ±1`.

Correction recorded at audit: a root number `ε ≠ 1` does not break
the functional-equation pairing. Dirichlet L-functions carry
nontrivial `ε` and still satisfy `Λ(s) = ε Λ(1 - s)`; for zeta,
`ε = 1` is the special fact. The control that breaks temperedness is
the shifted, off-unit-circle parameter, proved below: off the unit
circle, contragredient and conjugate part company.
-/

noncomputable section

namespace GppGL1TateFinite

/-- The unramified GL(1) local factor with parameter `α` at a prime
`p`: `L_p(s) = (1 - α p^{-s})⁻¹`. At `α = 1` this is the zeta factor
evaluated in `LocalTate.Finite.finite_evaluation`. -/
def localFactor (α : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - α * (p : ℂ) ^ (-s))⁻¹

/-- Tempered local factor as a convergent series: for `‖α‖ = 1` and
`Re s > 0`, the geometric series in `α p^{-s}` sums to the local
factor. This is the dictionary entry the evaluation in
`LocalTateEvaluations` is the `α = 1` case of. -/
theorem tempered_series_eq_localFactor (α : ℂ) (hα : ‖α‖ = 1)
    (p : ℕ) [Fact p.Prime] {s : ℂ} (hs : 0 < s.re) :
    ∑' k : ℕ, (α * (p : ℂ) ^ (-s)) ^ k = localFactor α p s := by
  apply tsum_geometric_of_norm_lt_one
  rw [norm_mul, hα, one_mul]
  exact LocalTate.Finite.padic_norm_lt_one p hs

/-- Temperedness is unitarity at GL(1): on the unit circle the
contragredient parameter `α⁻¹`, which the functional equation
exchanges `α` with, equals the complex conjugate parameter. -/
theorem tempered_dual_eq_conj {α : ℂ} (hα : ‖α‖ = 1) :
    α⁻¹ = starRingEnd ℂ α := by
  apply inv_eq_of_mul_eq_one_left
  have h := Complex.mul_conj α
  rw [Complex.normSq_eq_norm_sq, hα] at h
  rw [mul_comm]
  simpa using h

/-- The shifted control: off the unit circle, contragredient and
conjugate differ. Temperedness is exactly the locus where the two
descriptions of the dual agree; leaving it breaks the
temperedness-equals-unitarity dictionary, not the pairing. -/
theorem off_circle_dual_ne_conj {α : ℂ} (hα : α ≠ 0)
    (h : ‖α‖ ≠ 1) : α⁻¹ ≠ starRingEnd ℂ α := by
  intro heq
  apply h
  have hmul : α * starRingEnd ℂ α = 1 := by
    rw [← heq]
    exact mul_inv_cancel₀ hα
  have hnorm := Complex.mul_conj α
  rw [hmul, Complex.normSq_eq_norm_sq] at hnorm
  have : (‖α‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm.symm
  have hreal : ‖α‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg α, sq_nonneg (‖α‖ - 1)]

/-- The shadow exchange is an involution on parameters: applying the
contragredient twice returns the parameter, as `s ↦ 1 - s` applied
twice returns `s`. -/
theorem shadow_involution (α : ℂ) : (α⁻¹)⁻¹ = α :=
  inv_inv α

/-- The fixed locus of the shadow is exactly the self-dual parameters
`α = 1` and `α = -1`. -/
theorem shadow_fixed_iff {α : ℂ} (hα : α ≠ 0) :
    α⁻¹ = α ↔ α = 1 ∨ α = -1 := by
  constructor
  · intro h
    have hsq : α ^ 2 = 1 := by
      field_simp at h
      linear_combination -h
    exact sq_eq_one_iff.mp hsq
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Centre symmetry with root number: a completed function satisfying
`Λ s = ε Λ (1 - s)` obeys `Λ (1/2 + t) = ε Λ (1/2 - t)`. Nontrivial
`ε`, as Dirichlet L-functions carry, twists the centre symmetry; it
does not break it. Zeta is the special case `ε = 1`. -/
theorem centre_symmetry {Λ : ℂ → ℂ} {ε : ℂ}
    (hfe : ∀ s : ℂ, Λ s = ε * Λ (1 - s)) (t : ℂ) :
    Λ (1 / 2 + t) = ε * Λ (1 / 2 - t) := by
  rw [hfe (1 / 2 + t)]
  congr 2
  ring

/-- The `α = 1` attachment as a theorem, not only a docstring: the
GL(1) local factor at the trivial parameter is the zeta factor
evaluated in `LocalTate.Finite.finite_evaluation`. -/
theorem localFactor_one (p : ℕ) [Fact p.Prime] {s : ℂ}
    (hs : 0 < s.re) :
    localFactor 1 p s = LocalTate.Finite.localZetaPrime p s := by
  rw [LocalTate.Finite.finite_evaluation p hs]
  simp [localFactor]

end GppGL1TateFinite

end

#print axioms GppGL1TateFinite.tempered_series_eq_localFactor
#print axioms GppGL1TateFinite.tempered_dual_eq_conj
#print axioms GppGL1TateFinite.off_circle_dual_ne_conj
#print axioms GppGL1TateFinite.shadow_fixed_iff
#print axioms GppGL1TateFinite.centre_symmetry
#print axioms GppGL1TateFinite.localFactor_one
