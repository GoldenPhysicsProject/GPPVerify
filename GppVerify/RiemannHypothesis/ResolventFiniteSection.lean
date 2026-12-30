/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.Tactic

/-!
# Finite-section resolvent and the discriminant certificate

Attaches to `InfSchurReduction` (Claude): there the `Resolvent`
normal equation is the named analytic hypothesis. On a finite
section it is unconditional linear algebra. This module proves:

* **One-dimensional resolvent, explicit.** For `K = span {g}` with
  `Q g > 0`, the correction `k* = -(B v g / Q g) • g` solves the
  normal equation `B (v + k*) m = 0` for every `m ∈ K`, for every
  `v`. Hence `GppInfSchur.Resolvent B (span {g}) V` for any `V`,
  and the Schur value is exactly `Q v - (B v g)² / Q g`.
* **Discriminant certificate.** `Q ≥ 0` everywhere iff the diagonal
  is nonnegative and `(B f g)² ≤ Q f * Q g` for all `f, g`. The
  degenerate case is exact: `Q g = 0` with `Q ≥ 0` forces
  `B f g = 0` — radical directions are orthogonal to everything.

Scope: abstract symmetric bilinear form, one-dimensional section
and pairwise discriminant. The continuum passage is separate work.
-/

noncomputable section

namespace GppResolventFinite

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- Explicit one-dimensional resolvent correction. -/
def correction (g v : E) : E := (-(B v g / B g g)) • g

theorem correction_mem (g v : E) :
    correction (B := B) g v ∈ Submodule.span ℝ {g} :=
  Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The correction solves the normal equation on `span {g}`. -/
theorem correction_normal (hB : ∀ x y, B x y = B y x) {g : E} (hg : 0 < B g g) (v : E)
    {m : E} (hm : m ∈ Submodule.span ℝ {g}) :
    B (v + correction (B := B) g v) m = 0 := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  rw [← ht]
  simp only [correction, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  have hgg : B g g ≠ 0 := ne_of_gt hg
  field_simp
  rw [hB v g]
  ring

/-- Resolvent on a one-dimensional section, unconditional given
`Q g > 0`, for any complement `V`. -/
theorem resolvent_span_singleton (hB : ∀ x y, B x y = B y x) {g : E} (hg : 0 < B g g)
    (V : Submodule ℝ E) :
    GppInfSchur.Resolvent B (Submodule.span ℝ {g}) V := by
  intro v _
  exact ⟨correction (B := B) g v, correction_mem g v,
    fun m hm => correction_normal hB hg v hm⟩

/-- Schur value of the one-dimensional section, exact. -/
theorem schur_value (hB : ∀ x y, B x y = B y x) {g : E} (hg : 0 < B g g) (v : E) :
    GppInfSchur.Q B (v + correction (B := B) g v)
      = B v v - (B v g) ^ 2 / B g g := by
  have hgg : B g g ≠ 0 := ne_of_gt hg
  unfold GppInfSchur.Q correction
  simp only [map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB g v]
  field_simp
  ring

/-- Degenerate direction: `Q g = 0` and `Q ≥ 0` force `B f g = 0`. -/
theorem radical_orthogonal (hB : ∀ x y, B x y = B y x) (hQ : ∀ x, 0 ≤ B x x) {f g : E}
    (hg : B g g = 0) : B f g = 0 := by
  by_contra hne
  have h1 := hQ (f + (-(B f f + 1) / (2 * B f g)) • g)
  simp only [map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hg, mul_zero, add_zero] at h1
  rw [hB g f] at h1
  field_simp at h1
  nlinarith [h1]

/-- Discriminant from positivity. -/
theorem discriminant_of_nonneg (hB : ∀ x y, B x y = B y x) (hQ : ∀ x, 0 ≤ B x x) (f g : E) :
    (B f g) ^ 2 ≤ B f f * B g g := by
  rcases eq_or_lt_of_le (hQ g) with hg | hg
  · rw [← hg, mul_zero, radical_orthogonal hB hQ hg.symm]
    simp
  · have h := hQ (f - (B f g / B g g) • g)
    simp only [map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h
    rw [hB g f] at h
    have hgg : (0:ℝ) < B g g := hg
    have := mul_le_mul_of_nonneg_left h hgg.le
    field_simp at this ⊢
    nlinarith [this]

/-- The discriminant certificate, exact iff form: positivity is
diagonal nonnegativity together with the discriminant inequality
on every pair. -/
theorem nonneg_iff_discriminant (hB : ∀ x y, B x y = B y x) :
    (∀ x, 0 ≤ B x x) ↔
      (∀ x, 0 ≤ B x x) ∧ ∀ f g, (B f g) ^ 2 ≤ B f f * B g g :=
  ⟨fun h => ⟨h, fun f g => discriminant_of_nonneg hB h f g⟩,
   fun h => h.1⟩

end GppResolventFinite

end

#print axioms GppResolventFinite.correction_normal
#print axioms GppResolventFinite.resolvent_span_singleton
#print axioms GppResolventFinite.schur_value
#print axioms GppResolventFinite.radical_orthogonal
#print axioms GppResolventFinite.discriminant_of_nonneg
#print axioms GppResolventFinite.nonneg_iff_discriminant
