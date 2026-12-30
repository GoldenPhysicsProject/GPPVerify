/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The infimum-Schur form of the pole-neutral reduction: exact linear algebra

Let `B` be a symmetric bilinear form on a real vector space `E`, `Q x = B x x`, `K` a subspace (the
pole-neutral class) and `V` a second subspace (the vacuum complement).  This file proves, with the
K-resolvent as an explicit named hypothesis, the Schur-complement reduction that the finite Weil
Gram exhibits numerically.

* `Resolvent B K V`: for every `v ∈ V` there is `k ∈ K` with `B (v + k) m = 0` for all `m ∈ K`
  (the normal equation of `inf_{k ∈ K} Q (v + k)`).  It is a hypothesis of the theorems below, never a
  structure field.
* `complete_square`: for a resolvent pair `(v, k*)` and `k ∈ K`,
  `Q (v + k) = Q (v + k*) + Q (k - k*)`.
* `schur_reduction`: given `Resolvent`, `Q ≥ 0` on `K ⊔ V` iff `Q ≥ 0` on `K` and `Q (v + k*) ≥ 0` for
  every resolvent pair.  The second clause is the vacuum sign in infimum-Schur form: a statement about
  `K` through its resolvent, not a sign of `V` alone.
* `infimum_attained`: if `Q ≥ 0` on `K`, then `Q (v + k*)` is the least value of `Q (v + k)`, `k ∈ K`.
* `ExtensionJoint`, `extensionJoint_of_resolvent`, `nonneg_of_neutral_of_extension`: the positive-extension
  joint (a neutral `n ∈ K` with `Q n ≤ Q x` for each `x ∈ K ⊔ V`) follows from the resolvent plus the
  Schur sign through the representative `n = k - k*`, and conversely the joint with neutral positivity
  gives positivity of `Q`.
* `decoupled_fails`: the two-variable form `a² + 3ab + b²` has `Q ≥ 0` on `K = {b = 0}` and a positive
  diagonal on the complement, yet takes the value `-1` at `(1, -1)`; its Schur value is `-5/4 < 0`.

## Scope

Exact linear algebra over an abstract symmetric bilinear form.  The resolvent is the whole analytic
content and it is a hypothesis of each theorem that uses it.  Unconditional otherwise.
-/

noncomputable section

namespace GppInfSchur

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The quadratic form of a bilinear form. -/
def Q (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) : ℝ := B x x

/-- **The K-resolvent hypothesis** (named, never a field): every `v ∈ V` has a correction `k ∈ K` solving
the normal equation of `inf_{k ∈ K} Q (v + k)`. -/
def Resolvent (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K V : Submodule ℝ E) : Prop :=
  ∀ v ∈ V, ∃ k ∈ K, ∀ m ∈ K, B (v + k) m = 0

theorem Q_add (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (a b : E) :
    Q B (a + b) = Q B a + 2 * B a b + Q B b := by
  unfold Q
  simp only [map_add, LinearMap.add_apply]
  rw [hB b a]
  ring

/-- **Completing the square**: for a resolvent pair, `Q (v + k) = Q (v + k*) + Q (k - k*)`. -/
theorem complete_square (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (K : Submodule ℝ E) {v k' k : E} (hk' : k' ∈ K) (hk : k ∈ K)
    (hres : ∀ m ∈ K, B (v + k') m = 0) :
    Q B (v + k) = Q B (v + k') + Q B (k - k') := by
  have h1 : v + k = (v + k') + (k - k') := by abel
  have h0 : B (v + k') (k - k') = 0 := hres _ (K.sub_mem hk hk')
  rw [h1, Q_add B hB, h0]
  ring

/-- **The infimum-Schur reduction**: with the resolvent, `Q ≥ 0` on `K ⊔ V` iff `Q ≥ 0` on `K` and the
Schur values `Q (v + k*)` are nonnegative for every resolvent pair. -/
theorem schur_reduction (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (K V : Submodule ℝ E) (hR : Resolvent B K V) :
    (∀ x ∈ K ⊔ V, 0 ≤ Q B x) ↔
      (∀ k ∈ K, 0 ≤ Q B k) ∧
        ∀ v ∈ V, ∀ k' ∈ K, (∀ m ∈ K, B (v + k') m = 0) → 0 ≤ Q B (v + k') := by
  constructor
  · intro h
    refine ⟨fun k hk => h k (Submodule.mem_sup_left hk), ?_⟩
    intro v hv k' hk' _
    exact h _ (Submodule.add_mem _ (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hk'))
  · rintro ⟨hK, hS⟩ x hx
    obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨k', hk', hres⟩ := hR v hv
    have := complete_square B hB K hk' hk hres
    rw [add_comm k v, this]
    exact add_nonneg (hS v hv k' hk' hres) (hK _ (K.sub_mem hk hk'))

/-- **The infimum is attained at the resolvent point** when `Q ≥ 0` on `K`:
`Q (v + k*) ≤ Q (v + k)` for every `k ∈ K`. -/
theorem infimum_attained (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (K : Submodule ℝ E) (hK : ∀ k ∈ K, 0 ≤ Q B k) {v k' k : E} (hk' : k' ∈ K) (hk : k ∈ K)
    (hres : ∀ m ∈ K, B (v + k') m = 0) : Q B (v + k') ≤ Q B (v + k) := by
  have := complete_square B hB K hk' hk hres
  have h2 := hK _ (K.sub_mem hk hk')
  linarith

/-- **The positive-extension joint, abstract form**: every `x ∈ K ⊔ V` has a neutral `n ∈ K` with
`Q n ≤ Q x`. -/
def ExtensionJoint (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K V : Submodule ℝ E) : Prop :=
  ∀ x ∈ K ⊔ V, ∃ n ∈ K, Q B n ≤ Q B x

/-- The resolvent and the Schur sign give the extension joint, with representative `n = k - k*`. -/
theorem extensionJoint_of_resolvent (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (K V : Submodule ℝ E) (hR : Resolvent B K V)
    (hS : ∀ v ∈ V, ∀ k' ∈ K, (∀ m ∈ K, B (v + k') m = 0) → 0 ≤ Q B (v + k')) :
    ExtensionJoint B K V := by
  intro x hx
  obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨k', hk', hres⟩ := hR v hv
  refine ⟨k - k', K.sub_mem hk hk', ?_⟩
  have := complete_square B hB K hk' hk hres
  have h0 := hS v hv k' hk' hres
  rw [add_comm k v, this]
  linarith

/-- Neutral positivity plus the extension joint gives positivity on `K ⊔ V` (domination). -/
theorem nonneg_of_neutral_of_extension (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K V : Submodule ℝ E)
    (hK : ∀ k ∈ K, 0 ≤ Q B k) (hJ : ExtensionJoint B K V) : ∀ x ∈ K ⊔ V, 0 ≤ Q B x := by
  intro x hx
  obtain ⟨n, hn, hle⟩ := hJ x hx
  exact le_trans (hK n hn) hle

/-- The two-variable model `a² + 3ab + b²`. -/
def decoupledModel (a b : ℝ) : ℝ := a ^ 2 + 3 * a * b + b ^ 2

/-- **The decoupled reduction fails**: with `K = {b = 0}` the form is nonnegative on `K` and has a
positive diagonal on the complement `{a = 0}`, but it is negative at `(1, -1)`; completing the square
over `K` gives the Schur value `-5/4 b²`. -/
theorem decoupled_fails :
    (∀ a : ℝ, 0 ≤ decoupledModel a 0) ∧ 0 < decoupledModel 0 1 ∧ decoupledModel 1 (-1) < 0 ∧
      ∀ a b : ℝ, decoupledModel a b = (a + 3 * b / 2) ^ 2 - 5 / 4 * b ^ 2 := by
  refine ⟨fun a => by simp [decoupledModel, sq_nonneg], by norm_num [decoupledModel],
    by norm_num [decoupledModel], fun a b => by unfold decoupledModel; ring⟩

end GppInfSchur

end

#print axioms GppInfSchur.complete_square
#print axioms GppInfSchur.schur_reduction
#print axioms GppInfSchur.infimum_attained
#print axioms GppInfSchur.extensionJoint_of_resolvent
#print axioms GppInfSchur.nonneg_of_neutral_of_extension
#print axioms GppInfSchur.decoupled_fails
