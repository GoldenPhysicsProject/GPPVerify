/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Finite-dimensional resolvent from positive definiteness

Literal scope: abstract bilinear form `B`, finite-dimensional
submodule `K`, positive definite on `K`. The Gram map
`K → Module.Dual ℝ K` is injective by positive definiteness and
surjective by equal finite rank, so the normal equation is
solvable: `GppInfSchur.Resolvent B K V` for every `V`.
Positive definiteness is sufficient; a degenerate `K` with
nonzero radical makes the Gram map non-injective.
-/

noncomputable section

namespace GppResolventFiniteDim

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- The Gram map of `B` restricted to `K`. -/
def gramMap (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Submodule ℝ E) :
    K →ₗ[ℝ] Module.Dual ℝ K where
  toFun k :=
    { toFun := fun m => B k m
      map_add' := fun m n => by simp
      map_smul' := fun r m => by simp }
  map_add' k l := by
    ext m
    simp
  map_smul' r k := by
    ext m
    simp

theorem gramMap_apply (K : Submodule ℝ E) (k m : K) :
    gramMap B K k m = B k m := rfl

/-- Positive definiteness on `K` makes the Gram map injective. -/
theorem gramMap_injective (K : Submodule ℝ E)
    (hpd : ∀ k ∈ K, k ≠ 0 → 0 < B k k) :
    Function.Injective (gramMap B K) := by
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro k hk
  by_contra hk0
  have hkk : B k k = 0 := by
    have := LinearMap.congr_fun hk k
    simpa [gramMap_apply] using this
  exact ne_of_gt (hpd k k.2 (fun h => hk0 (Subtype.ext h))) hkk

/-- Finite-dimensional positive definite `K` supplies the
resolvent for every complement `V`. -/
theorem resolvent_of_posDef (K V : Submodule ℝ E)
    [FiniteDimensional ℝ K]
    (hpd : ∀ k ∈ K, k ≠ 0 → 0 < B k k) :
    GppInfSchur.Resolvent B K V := by
  intro v _hv
  have hinj := gramMap_injective K hpd
  have hsurj : Function.Surjective (gramMap B K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hinj
  obtain ⟨k, hk⟩ := hsurj
    { toFun := fun m => -B v m
      map_add' := fun m n => by simp only [map_add, LinearMap.add_apply, neg_add, add_comm]
      map_smul' := fun r m => by simp }
  refine ⟨k, k.2, fun m hm => ?_⟩
  have h := LinearMap.congr_fun hk ⟨m, hm⟩
  simp only [gramMap_apply, LinearMap.coe_mk, AddHom.coe_mk] at h
  have : B (v + k) m = B v m + B k m := by simp
  rw [this, h]
  ring

/-- Degenerate falsifier: a nonzero radical direction in `K`
makes the Gram map non-injective. -/
theorem gramMap_not_injective_of_radical (K : Submodule ℝ E)
    {k : K} (hk0 : k ≠ 0) (hk : ∀ m : K, B k m = 0) :
    ¬ Function.Injective (gramMap B K) := by
  intro hinj
  apply hk0
  apply hinj
  ext m
  simp [gramMap_apply, hk m]

end GppResolventFiniteDim

end

#print axioms GppResolventFiniteDim.gramMap_injective
#print axioms GppResolventFiniteDim.resolvent_of_posDef
#print axioms GppResolventFiniteDim.gramMap_not_injective_of_radical
