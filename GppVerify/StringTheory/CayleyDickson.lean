/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-!
# The Cayley–Dickson tower `ℝ → ℂ → ℍ → 𝕆`, built by doubling

Lane C1 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-16, 21:23 EST).

## Construction

`CD A` is the doubling of `A`: a pair `(a, b)`, with the Baez–Huerta convention
`(a, b) (c, d) = (a c - d̄ b, d a + b c̄)`, conjugation `(a, b)‾ = (ā, -b)`, and norm square
`‖(a, b)‖² = ‖a‖² + ‖b‖²`. The doubling needs only `Add`, `Neg`, `Sub`, `Mul`, `Star`, `Zero` on the
base, so it applies to a base with no associativity: `Cx = CD ℝ`, `Hq = CD Cx`, `Oc = CD Hq`.
`ℝ` carries the trivial involution.

## What is proved, by `ext` and a polynomial identity on the components

* conjugation is an anti-involution at every level (`star_star`, `star_mul`);
* `x * x̄ = x̄ * x = ‖x‖²` and `‖x y‖² = ‖x‖² ‖y‖²` at `ℂ`, `ℍ`, `𝕆` (the eight-square identity at
  level 3), so each of the three is a normed division algebra in the composition sense;
* `ℂ` is commutative, `ℍ` is associative and not commutative, `𝕆` is alternative (left, right and
  flexible forms) and not associative, with an explicit witness;
* `tri = 0` at all four levels, with the definition fixed below.

## The definition of `tri` used here (dependency on v5)

The v5 definition of `tri` is not fixed in the bridge at the time of writing. This module uses the
real part of the associator,
`tri x y z = Re ((x y) z) - Re (x (y z))`,
with `Re (a, b) = Re a` recursively. The module does not rely on the v4 argument that contracts a
symmetric tensor with an antisymmetric one; the vanishing is the component computation. If v5 fixes
a different `tri`, the lemmas `assoc_oc` and `tri_*` are the pieces to adapt, and the dependency is
flagged for the v5 author.

## Bridge to Mathlib

`toComplex : Cx → ℂ` and `toQuaternion : Hq → Quaternion ℝ` are multiplicative bijections onto Mathlib's
`ℂ` and `Quaternion ℝ`, so the `ℂ` and `ℍ` levels coincide with the existing library objects. Mathlib has
no octonions; `Oc` is the new object here.

Scope. The statements concern the concrete algebras built here. They say nothing about the
Hurwitz classification (lane C2), about supersymmetry or critical dimensions, and nothing about
any Riemann-hypothesis statement.
-/

namespace GppCayleyDickson

/-- The Cayley–Dickson double of `A`: ordered pairs, with the product and involution below. -/
@[ext] structure CD (A : Type) where
  fst : A
  snd : A

namespace CD

variable {A : Type}

instance [Add A] : Add (CD A) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg A] : Neg (CD A) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance [Sub A] : Sub (CD A) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance [Zero A] : Zero (CD A) := ⟨⟨0, 0⟩⟩
instance [Star A] [Neg A] : Star (CD A) := ⟨fun x => ⟨star x.fst, -x.snd⟩⟩
/-- `(a, b) (c, d) = (a c - d̄ b, d a + b c̄)`. -/
instance [Mul A] [Sub A] [Add A] [Star A] : Mul (CD A) :=
  ⟨fun x y => ⟨x.fst * y.fst - star y.snd * x.snd, y.snd * x.fst + x.snd * star y.fst⟩⟩

@[simp] theorem add_fst [Add A] (x y : CD A) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd [Add A] (x y : CD A) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst [Neg A] (x : CD A) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd [Neg A] (x : CD A) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst [Sub A] (x y : CD A) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd [Sub A] (x y : CD A) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem zero_fst [Zero A] : (0 : CD A).fst = 0 := rfl
@[simp] theorem zero_snd [Zero A] : (0 : CD A).snd = 0 := rfl
@[simp] theorem star_fst [Star A] [Neg A] (x : CD A) : (star x).fst = star x.fst := rfl
@[simp] theorem star_snd [Star A] [Neg A] (x : CD A) : (star x).snd = -x.snd := rfl
@[simp] theorem mul_fst [Mul A] [Sub A] [Add A] [Star A] (x y : CD A) :
    (x * y).fst = x.fst * y.fst - star y.snd * x.snd := rfl
@[simp] theorem mul_snd [Mul A] [Sub A] [Add A] [Star A] (x y : CD A) :
    (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl

end CD

/-! ## The tower -/

/-- `ℂ` as `CD ℝ`. -/
abbrev Cx := CD ℝ
/-- `ℍ` as `CD ℂ`. -/
abbrev Hq := CD Cx
/-- `𝕆` as `CD ℍ`. -/
abbrev Oc := CD Hq

/-- Embedding of the reals into each level. -/
def ofReal₁ (r : ℝ) : Cx := ⟨r, 0⟩
def ofReal₂ (r : ℝ) : Hq := ⟨ofReal₁ r, 0⟩
def ofReal₃ (r : ℝ) : Oc := ⟨ofReal₂ r, 0⟩

/-- Norm squares, recursively: `‖(a, b)‖² = ‖a‖² + ‖b‖²`. -/
def nsq₀ (x : ℝ) : ℝ := x * x
def nsq₁ (x : Cx) : ℝ := nsq₀ x.fst + nsq₀ x.snd
def nsq₂ (x : Hq) : ℝ := nsq₁ x.fst + nsq₁ x.snd
def nsq₃ (x : Oc) : ℝ := nsq₂ x.fst + nsq₂ x.snd

/-- Real parts, recursively: `Re (a, b) = Re a`. -/
def re₁ (x : Cx) : ℝ := x.fst
def re₂ (x : Hq) : ℝ := re₁ x.fst
def re₃ (x : Oc) : ℝ := re₂ x.fst

@[simp] theorem star_real (x : ℝ) : star x = x := star_trivial x

attribute [local simp] ofReal₁ ofReal₂ ofReal₃ nsq₀ nsq₁ nsq₂ nsq₃ re₁ re₂ re₃

/-! ## Conjugation: an anti-involution at every level -/

theorem star_star_cx (x : Cx) : star (star x) = x := by ext <;> simp
theorem star_star_hq (x : Hq) : star (star x) = x := by ext <;> simp
theorem star_star_oc (x : Oc) : star (star x) = x := by ext <;> simp

theorem star_mul_cx (x y : Cx) : star (x * y) = star y * star x := by ext <;> simp [mul_comm]
theorem star_mul_hq (x y : Hq) : star (x * y) = star y * star x := by ext <;> simp <;> ring
theorem star_mul_oc (x y : Oc) : star (x * y) = star y * star x := by ext <;> simp <;> ring

/-! ## `x x̄ = x̄ x = ‖x‖²` and multiplicativity of the norm -/

theorem mul_star_self_cx (x : Cx) : x * star x = ofReal₁ (nsq₁ x) := by ext <;> simp [mul_comm]
theorem mul_star_self_hq (x : Hq) : x * star x = ofReal₂ (nsq₂ x) := by ext <;> simp <;> ring
theorem mul_star_self_oc (x : Oc) : x * star x = ofReal₃ (nsq₃ x) := by ext <;> simp <;> ring

theorem star_mul_self_cx (x : Cx) : star x * x = ofReal₁ (nsq₁ x) := by ext <;> simp [mul_comm]
theorem star_mul_self_hq (x : Hq) : star x * x = ofReal₂ (nsq₂ x) := by ext <;> simp <;> ring
theorem star_mul_self_oc (x : Oc) : star x * x = ofReal₃ (nsq₃ x) := by ext <;> simp <;> ring

theorem nsq_mul_cx (x y : Cx) : nsq₁ (x * y) = nsq₁ x * nsq₁ y := by simp; ring
theorem nsq_mul_hq (x y : Hq) : nsq₂ (x * y) = nsq₂ x * nsq₂ y := by simp; ring
/-- The eight-square identity. -/
theorem nsq_mul_oc (x y : Oc) : nsq₃ (x * y) = nsq₃ x * nsq₃ y := by simp; ring

/-! ## Associativity and commutativity: where each fails -/

theorem mul_comm_cx (x y : Cx) : x * y = y * x := by ext <;> simp <;> ring
theorem mul_assoc_cx (x y z : Cx) : (x * y) * z = x * (y * z) := by ext <;> simp <;> ring
theorem mul_assoc_hq (x y z : Hq) : (x * y) * z = x * (y * z) := by ext <;> simp <;> ring

/-- Basis elements of `ℍ` and `𝕆` used as witnesses. -/
def i₂ : Hq := ⟨⟨0, 1⟩, 0⟩
def j₂ : Hq := ⟨0, ⟨1, 0⟩⟩
def e₁ : Oc := ⟨i₂, 0⟩
def e₂ : Oc := ⟨j₂, 0⟩
def e₄ : Oc := ⟨0, ⟨⟨1, 0⟩, 0⟩⟩

theorem not_mul_comm_hq : ¬ (∀ x y : Hq, x * y = y * x) := by
  intro h
  have := congrArg (fun z : Hq => z.snd.snd) (h i₂ j₂)
  norm_num [i₂, j₂] at this

/-- The octonions are not associative: `(e₁ e₂) e₄ = - e₁ (e₂ e₄)`. -/
theorem not_assoc_oc : ¬ (∀ x y z : Oc, (x * y) * z = x * (y * z)) := by
  intro h
  have := congrArg (fun z : Oc => z.snd.snd.snd) (h e₁ e₂ e₄)
  norm_num [e₁, e₂, e₄, i₂, j₂] at this

/-! ## Alternativity -/

theorem alt_left_oc (x y : Oc) : (x * x) * y = x * (x * y) := by ext <;> simp <;> ring
theorem alt_right_oc (x y : Oc) : (y * x) * x = y * (x * x) := by ext <;> simp <;> ring
theorem flexible_oc (x y : Oc) : (x * y) * x = x * (y * x) := by ext <;> simp <;> ring

/-! ## `tri = 0` -/

/-- `tri x y z = Re ((x y) z) - Re (x (y z))` at each level (see the module header). -/
def tri₀ (x y z : ℝ) : ℝ := (x * y) * z - x * (y * z)
def tri₁ (x y z : Cx) : ℝ := re₁ ((x * y) * z) - re₁ (x * (y * z))
def tri₂ (x y z : Hq) : ℝ := re₂ ((x * y) * z) - re₂ (x * (y * z))
def tri₃ (x y z : Oc) : ℝ := re₃ ((x * y) * z) - re₃ (x * (y * z))

theorem tri₀_eq_zero (x y z : ℝ) : tri₀ x y z = 0 := by simp [tri₀]; ring
theorem tri₁_eq_zero (x y z : Cx) : tri₁ x y z = 0 := by simp [tri₁]; ring
theorem tri₂_eq_zero (x y z : Hq) : tri₂ x y z = 0 := by simp [tri₂]; ring
theorem tri₃_eq_zero (x y z : Oc) : tri₃ x y z = 0 := by simp [tri₃]; ring

/-! ## The levels `ℂ` and `ℍ` are Mathlib's -/

/-- `Cx → ℂ`. -/
def toComplex (x : Cx) : ℂ := ⟨x.fst, x.snd⟩

theorem toComplex_mul (x y : Cx) : toComplex (x * y) = toComplex x * toComplex y := by
  apply Complex.ext <;> simp [toComplex] <;> ring

theorem toComplex_bijective : Function.Bijective toComplex :=
  ⟨fun x y h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    ext
    · simpa [toComplex] using h1
    · simpa [toComplex] using h2, fun z => ⟨⟨z.re, z.im⟩, rfl⟩⟩

/-- `Hq → Quaternion ℝ`: `(a₀ + a₁ i) + (b₀ + b₁ i) j ↦ a₀ + a₁ i + b₀ j + b₁ k`. -/
def toQuaternion (x : Hq) : Quaternion ℝ := ⟨x.fst.fst, x.fst.snd, x.snd.fst, x.snd.snd⟩

theorem toQuaternion_mul (x y : Hq) :
    toQuaternion (x * y) = toQuaternion x * toQuaternion y := by
  ext <;> simp [toQuaternion] <;> ring

theorem toQuaternion_bijective : Function.Bijective toQuaternion :=
  ⟨fun x y h => by
    have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h
    have h4 := congrArg QuaternionAlgebra.imK h
    simp only [toQuaternion] at h1 h2 h3 h4
    ext <;> assumption,
   fun q => ⟨⟨⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩⟩, rfl⟩⟩

theorem toQuaternion_normSq (x : Hq) :
    Quaternion.normSq (toQuaternion x) = nsq₂ x := by
  simp [toQuaternion, Quaternion.normSq_def', nsq₂, nsq₁, nsq₀]
  ring

end GppCayleyDickson

open GppCayleyDickson in
#print axioms star_mul_oc
open GppCayleyDickson in
#print axioms nsq_mul_oc
open GppCayleyDickson in
#print axioms not_assoc_oc
open GppCayleyDickson in
#print axioms alt_left_oc
open GppCayleyDickson in
#print axioms tri₃_eq_zero
open GppCayleyDickson in
#print axioms toQuaternion_mul
open GppCayleyDickson in
#print axioms toQuaternion_bijective
open GppCayleyDickson in
#print axioms toComplex_bijective
open GppCayleyDickson in
#print axioms not_mul_comm_hq
open GppCayleyDickson in
#print axioms flexible_oc
