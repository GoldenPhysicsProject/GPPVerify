import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Lovelock's theorem: precise statement and proved algebraic core

This module replaces the `open_lovelock_theorem : True` stub formerly in
`GeneralRelativity/Rigidity.lean`.  It does **not** prove Lovelock's theorem
(1971).  What it does, exactly:

1. It states the theorem precisely as `LovelockStatement`, relative to an
   explicit `MetricData` interface: a type of metrics, the Einstein tensor
   and metric tensor assignments, a divergence operator, and a
   "at most second order in derivatives of the metric" predicate.  Mathlib
   has no Lorentzian differential geometry, no Levi-Civita connection on a
   manifold bundle, and no Ricci/Einstein tensor, so the interface is the
   honest boundary: instantiating `MetricData` with real differential
   geometry and then proving `LovelockStatement` for that instance is the
   remaining obligation, and it is a known theorem to formalize, not an
   named target.
2. It proves the relations that do not need differential geometry:
   the conclusion form `a • G + b • g` is symmetric and divergence-free
   whenever `G` and `g` are, and the coefficients `(a, b)` are unique
   whenever `G` and `g` are linearly independent at one metric.
3. It proves the dimension-counting heart of Lovelock's argument in
   miniature: an alternating 5-index tensor on a 4-dimensional index set
   vanishes (`alternating5_eq_zero`), because any 5 indices drawn from
   `Fin 4` collide.  This is the combinatorial reason the higher Lovelock
   tensors, which exist in dimension `≥ 5`, are absent in dimension 4.
-/

namespace GppLovelock

/-- A `(0,2)`-tensor at a point of a 4-manifold, as a bare array.
    No metric, connection, or manifold structure is claimed here. -/
abbrev Tensor4 : Type := Fin 4 → Fin 4 → ℝ

/-- Symmetry of a `(0,2)`-tensor array. -/
def IsSymmetric (A : Tensor4) : Prop :=
  ∀ i j, A i j = A j i

/-- The differential-geometric interface Lovelock's theorem is about.

    `Metric` is the type of (Lorentzian) metrics on a fixed 4-manifold,
    `einstein` and `metricTensor` are the Einstein tensor `G` and the
    metric `g` as assignments depending on the metric, `divergence` is
    the covariant divergence `∇^μ A_{μν}` of a tensor assignment, and
    `secondOrder` says a tensor assignment is built from the metric and
    its derivatives of order at most two.  The two linearity fields are
    the only properties of divergence used below; they hold for the real
    covariant divergence.  Nothing in this structure asserts that such
    data exists in Mathlib — constructing it is the machinery gap. -/
structure MetricData where
  Metric : Type
  einstein : Metric → Tensor4
  metricTensor : Metric → Tensor4
  divergence : (Metric → Tensor4) → Metric → Fin 4 → ℝ
  secondOrder : (Metric → Tensor4) → Prop
  divergence_add : ∀ (A B : Metric → Tensor4) (m : Metric),
    divergence (fun m' => A m' + B m') m = divergence A m + divergence B m
  divergence_smul : ∀ (c : ℝ) (A : Metric → Tensor4) (m : Metric),
    divergence (fun m' => c • A m') m = c • divergence A m

/-- **Lovelock's theorem (1971), stated precisely relative to `MetricData`.**

    In four dimensions, every symmetric, divergence-free tensor assignment
    built from the metric at most second order in derivatives is
    `a • G + b • g` for constants `a b : ℝ` (the Einstein tensor plus a
    cosmological-constant term).  This is a definition of the obligation,
    not a proof of it. -/
def LovelockStatement (D : MetricData) : Prop :=
  ∀ A : D.Metric → Tensor4,
    (∀ m, IsSymmetric (A m)) →
    (∀ m, D.divergence A m = 0) →
    D.secondOrder A →
    ∃ a b : ℝ, ∀ m, A m = a • D.einstein m + b • D.metricTensor m

/-- The Lovelock conclusion form is symmetric whenever `G` and `g` are. -/
theorem symmetric_smul_add {G g : Tensor4} (hG : IsSymmetric G) (hg : IsSymmetric g)
    (a b : ℝ) : IsSymmetric (a • G + b • g) := by
  intro i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hG i j, hg i j]

/-- The Lovelock conclusion form is divergence-free whenever `G` and `g`
    are (the contracted Bianchi identity `∇^μ G_{μν} = 0` and metric
    compatibility `∇^μ g_{μν} = 0` are the two inputs; both are proved
    elsewhere in this tree at the array level). -/
theorem divergence_smul_add (D : MetricData) (a b : ℝ)
    (hG : ∀ m, D.divergence D.einstein m = 0)
    (hg : ∀ m, D.divergence D.metricTensor m = 0) (m : D.Metric) :
    D.divergence (fun m' => a • D.einstein m' + b • D.metricTensor m') m = 0 := by
  rw [D.divergence_add, D.divergence_smul, D.divergence_smul, hG m, hg m]
  funext i
  simp

/-- The coefficients in the Lovelock conclusion are unique as soon as the
    Einstein tensor and the metric are linearly independent at one metric
    (in the concrete sense that `a • G + b • g = 0` forces `a = b = 0`).
    So `a` and `b` in `LovelockStatement` are invariants of `A`, not
    choices. -/
theorem coefficients_unique {G g : Tensor4}
    (hindep : ∀ a b : ℝ, a • G + b • g = 0 → a = 0 ∧ b = 0)
    {a b a' b' : ℝ} (h : a • G + b • g = a' • G + b' • g) :
    a = a' ∧ b = b' := by
  have hzero : (a - a') • G + (b - b') • g = 0 := by
    funext i j
    have hij := congrFun (congrFun h i) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hij ⊢
    linarith
  obtain ⟨ha, hb⟩ := hindep _ _ hzero
  constructor <;> linarith

/-- Any 5 indices drawn from `Fin 4` collide: the pigeonhole fact behind
    the absence of higher Lovelock tensors in four dimensions. -/
theorem exists_collision_fin5_fin4 (f : Fin 5 → Fin 4) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  have h := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  obtain ⟨i, j, hne, hcoll⟩ := h
  exact ⟨i, j, hne, hcoll⟩

/-- An alternating 5-index array on `Fin 4` vanishes identically.

    `T` is alternating in the concrete sense that swapping the values at
    two index positions negates it.  Since any 5 indices in `Fin 4`
    collide, some swap leaves the index tuple unchanged, forcing
    `T f = -T f`.  This is the exact combinatorial step that kills the
    Gauss–Bonnet and higher Lovelock tensors in dimension 4 while they
    survive in dimension `≥ 5`. -/
theorem alternating5_eq_zero (T : (Fin 5 → Fin 4) → ℝ)
    (halt : ∀ (f : Fin 5 → Fin 4) (i j : Fin 5), i ≠ j →
      T (Function.update (Function.update f i (f j)) j (f i)) = -T f)
    (f : Fin 5 → Fin 4) : T f = 0 := by
  obtain ⟨i, j, hij, hcoll⟩ := exists_collision_fin5_fin4 f
  have hswap : Function.update (Function.update f i (f j)) j (f i) = f := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [Function.update_self, hcoll]
    · by_cases hki : k = i
      · subst hki
        simp [Function.update_of_ne hij, Function.update_self, hcoll]
      · simp [Function.update_of_ne hk, Function.update_of_ne hki]
  have h := halt f i j hij
  rw [hswap] at h
  linarith

#print axioms coefficients_unique
#print axioms alternating5_eq_zero

end GppLovelock
