/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.InfSchurReduction
import Mathlib.Tactic

/-!
# Normal representatives and moment representers: where attainment lives

Daniel's order (2026-12-29): figure out `e_corr`. Abstractly, with two
coordinate functionals `φ1, φ0` (the pole moments), a coordinate basis
`e1, e0`, and a bilinear form `B` (the Weil form), this module locates
the resolvent obligation exactly:

* `factor_of_vanishes_on_neutral`: a linear functional vanishing on the
  neutral class `ker φ1 ∩ ker φ0` is a combination of the coordinates.
* `normal_iff_exists`: `a` is normal (`B a m = 0` for neutral `m`) iff
  `B a ·` is a combination `α φ1 + β φ0`.
* `normal_of_representer`: a representer of `φ1` or `φ0` is normal.
* `schur_entry_eq`: for normal `a` and `b` with the coordinates of `e`,
  `B a b = B a e` — Schur entries are pairings with the basis.
* `exists_representers_of_normal_det`: normal representatives `a1, a0`
  of the basis cosets whose pairing determinant
  `B a1 e1 * B a0 e0 - B a1 e0 * B a0 e1` is nonzero yield representers
  of both coordinates, by the explicit $2 \times 2$ inverse.

Correction to the route as first stated: representers alone do not give
the resolvent, and the resolvent alone does not give representers; both
directions pass through the determinant. The singular case — Schur
matrix positive semidefinite with zero determinant — is exactly where
attainment can hold while representers fail, or conversely. Whether the
pole moments are representable in the test class, or only approximable
by packets escaping to the pole, is the named obligation; finite-section
representer norms blowing up is its falsifier. Nothing here asserts it.
-/

noncomputable section

namespace GppNormalRepresenters

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Neutral: both coordinates vanish. -/
def Neutral (φ1 φ0 : E →ₗ[ℝ] ℝ) (m : E) : Prop := φ1 m = 0 ∧ φ0 m = 0

/-- Normal: `B`-orthogonal to every neutral element. -/
def Normal (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (φ1 φ0 : E →ₗ[ℝ] ℝ) (a : E) : Prop :=
  ∀ m, Neutral φ1 φ0 m → B a m = 0

/-- **Factorization**: a functional vanishing on the neutral class is a
combination of the two coordinates. -/
theorem factor_of_vanishes_on_neutral {φ1 φ0 : E →ₗ[ℝ] ℝ} {e1 e0 : E}
    (h11 : φ1 e1 = 1) (h10 : φ1 e0 = 0) (h01 : φ0 e1 = 0) (h00 : φ0 e0 = 1)
    {L : E →ₗ[ℝ] ℝ} (hL : ∀ m, Neutral φ1 φ0 m → L m = 0) (m : E) :
    L m = L e1 * φ1 m + L e0 * φ0 m := by
  have hneut : Neutral φ1 φ0 (m - φ1 m • e1 - φ0 m • e0) := by
    constructor <;> simp [map_sub, map_smul, h11, h10, h01, h00]
  have hzero := hL _ hneut
  simp only [map_sub, map_smul, smul_eq_mul] at hzero
  linarith

/-- **Normal characterization**: normal iff the pairing functional is a
combination of the coordinates. -/
theorem normal_iff_exists {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {φ1 φ0 : E →ₗ[ℝ] ℝ}
    {e1 e0 : E} (h11 : φ1 e1 = 1) (h10 : φ1 e0 = 0) (h01 : φ0 e1 = 0)
    (h00 : φ0 e0 = 1) (a : E) :
    Normal B φ1 φ0 a ↔ ∃ α β : ℝ, ∀ m, B a m = α * φ1 m + β * φ0 m := by
  constructor
  · intro ha
    refine ⟨B a e1, B a e0, fun m => ?_⟩
    exact factor_of_vanishes_on_neutral h11 h10 h01 h00 ha m
  · rintro ⟨α, β, h⟩ m hm
    rw [h m, hm.1, hm.2]
    ring

/-- A representer of a coordinate is normal. -/
theorem normal_of_representer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {φ1 φ0 : E →ₗ[ℝ] ℝ}
    {a : E} (h : ∀ m, B a m = φ1 m) : Normal B φ1 φ0 a := by
  intro m hm
  rw [h m, hm.1]

theorem normal_of_representer0 {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {φ1 φ0 : E →ₗ[ℝ] ℝ}
    {a : E} (h : ∀ m, B a m = φ0 m) : Normal B φ1 φ0 a := by
  intro m hm
  rw [h m, hm.2]

/-- **Schur entries are basis pairings**: for normal `a`, pairing with
any representative of a coset equals pairing with the basis element. -/
theorem schur_entry_eq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {φ1 φ0 : E →ₗ[ℝ] ℝ}
    {a b e : E} (ha : Normal B φ1 φ0 a)
    (h1 : φ1 b = φ1 e) (h0 : φ0 b = φ0 e) : B a b = B a e := by
  have hneut : Neutral φ1 φ0 (b - e) := by
    constructor <;> simp [map_sub, h1, h0]
  have hzero := ha _ hneut
  simp only [map_sub, LinearMap.sub_apply] at hzero
  linarith

/-- **Representers from normal representatives with nonzero determinant**,
by the explicit $2 \times 2$ inverse. -/
theorem exists_representers_of_normal_det {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {φ1 φ0 : E →ₗ[ℝ] ℝ} {e1 e0 a1 a0 : E}
    (h11 : φ1 e1 = 1) (h10 : φ1 e0 = 0) (h01 : φ0 e1 = 0) (h00 : φ0 e0 = 1)
    (ha1 : Normal B φ1 φ0 a1) (ha0 : Normal B φ1 φ0 a0)
    (hdet : B a1 e1 * B a0 e0 - B a1 e0 * B a0 e1 ≠ 0) :
    ∃ r1 r0 : E, (∀ m, B r1 m = φ1 m) ∧ (∀ m, B r0 m = φ0 m) := by
  set D := B a1 e1 * B a0 e0 - B a1 e0 * B a0 e1 with hDdef
  have hfact1 : ∀ m, B a1 m = B a1 e1 * φ1 m + B a1 e0 * φ0 m :=
    fun m => factor_of_vanishes_on_neutral h11 h10 h01 h00 ha1 m
  have hfact0 : ∀ m, B a0 m = B a0 e1 * φ1 m + B a0 e0 * φ0 m :=
    fun m => factor_of_vanishes_on_neutral h11 h10 h01 h00 ha0 m
  refine ⟨D⁻¹ • (B a0 e0 • a1 - B a1 e0 • a0),
    D⁻¹ • (-(B a0 e1) • a1 + B a1 e1 • a0), fun m => ?_, fun m => ?_⟩
  · simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, hfact1 m, hfact0 m]
    field_simp
    ring
  · simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, hfact1 m, hfact0 m]
    field_simp
    ring

end GppNormalRepresenters

end

#print axioms GppNormalRepresenters.factor_of_vanishes_on_neutral
#print axioms GppNormalRepresenters.normal_iff_exists
#print axioms GppNormalRepresenters.exists_representers_of_normal_det
