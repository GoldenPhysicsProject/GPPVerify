/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.StringTheory.CayleyDickson
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Hurwitz classification as a named hypothesis

Lane C2 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-16, 21:23 EST).

## The hypothesis

`HurwitzClassification` is a `Prop`, not an axiom. It says: every finite-dimensional real vector
space `A` with a norm, a bilinear unital multiplication, a multiplicative norm and a nonzero
element (`IsAbsoluteValuedAlgebra A`, whose `nontrivial` field excludes the zero algebra) has
dimension `1`, `2`, `4` or `8` and is isometrically isomorphic,
as a unital algebra, to `ℝ`, to `Cx`, to `Hq` or to `Oc` respectively (the concrete tower of
`CayleyDickson.lean`). No associativity is assumed. Unitality is part of the premise: without a
unit the classification is false (an isotope such as `x ∘ y = x̄ ȳ` on `ℂ` is a division algebra
that is not isomorphic to `ℂ` as an algebra).

The hard direction is **imported as a hypothesis**: the classical source is Hurwitz 1898 for norms
coming from a quadratic form and Albert 1947 with Urbanik–Wright 1960 for an arbitrary
multiplicative norm. Every
declaration below that uses it takes `h : HurwitzClassification` as an explicit hypothesis, so the
dependence is visible in each statement.

## What is proved unconditionally

* `hurwitz_dimensions_arith`: `{3, 4, 6, 10} = {1, 2, 4, 8} + 2` as finite sets, the arithmetic
  behind the classical Green–Schwarz dimensions.
* The premise is inhabited and the conclusion holds on the three levels for which the library
  already has a normed space: `ℝ`, `ℂ` and `ℍ[ℝ]` (`isAbsoluteValuedAlgebra_real`,
  `…_complex`, `…_quaternion`, with `hurwitz_conclusion_real`, `…_complex`, `…_quaternion`).
  This shows the hypothesis is not vacuous and agrees with the concrete tower on those levels.
* The `Oc` clause of the conclusion is the one clause without an inhabited instance in this
  module: the premise needs a `NormedAddCommGroup` and `NormedSpace ℝ` structure on `Oc`, which
  this module does not build.

## What is conditional on `h`

* `dimension_mem_of_hurwitz`: `finrank ℝ A ∈ {1, 2, 4, 8}`.
* `green_schwarz_classical_dimension`: `finrank ℝ A + 2 ∈ {3, 4, 6, 10}`. The statement is the
  dimension arithmetic behind the classical Green–Schwarz dimensions, which is what is proved.
  Quantum consistency of the string needs anomaly cancellation and singles out `D = 10`; that is outside
  this module.

Scope. The statements concern the named hypothesis and its consequences. They say nothing about
supersymmetry beyond the arithmetic above, and nothing about any Riemann-hypothesis statement.
-/

namespace GppCayleyDickson

namespace CD

variable {A : Type}

instance [One A] [Zero A] : One (CD A) := ⟨⟨1, 0⟩⟩
instance [SMul ℝ A] : SMul ℝ (CD A) := ⟨fun r x => ⟨r • x.fst, r • x.snd⟩⟩

@[simp] theorem one_fst [One A] [Zero A] : (1 : CD A).fst = 1 := rfl
@[simp] theorem one_snd [One A] [Zero A] : (1 : CD A).snd = 0 := rfl
@[simp] theorem smul_fst [SMul ℝ A] (r : ℝ) (x : CD A) : (r • x).fst = r • x.fst := rfl
@[simp] theorem smul_snd [SMul ℝ A] (r : ℝ) (x : CD A) : (r • x).snd = r • x.snd := rfl

end CD

/-! ## The premise: a real normed vector space with a unital multiplicative norm -/

/-- A real normed space with a bilinear unital multiplication and `‖x y‖ = ‖x‖ ‖y‖`.
No associativity is assumed. -/
class IsAbsoluteValuedAlgebra (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Mul A] [One A] : Prop where
  mul_add : ∀ x y z : A, x * (y + z) = x * y + x * z
  add_mul : ∀ x y z : A, (x + y) * z = x * z + y * z
  smul_mul : ∀ (r : ℝ) (x y : A), (r • x) * y = r • (x * y)
  mul_smul : ∀ (r : ℝ) (x y : A), x * (r • y) = r • (x * y)
  one_mul : ∀ x : A, 1 * x = x
  mul_one : ∀ x : A, x * 1 = x
  norm_mul : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖
  nontrivial : ∃ x : A, x ≠ 0

/-- `φ : A → B` is a bijective unital algebra isomorphism of real vector spaces that carries the
norm square of `A` to the given norm square on `B`. -/
structure IsIsometricAlgebraIso {A B : Type} [Add A] [SMul ℝ A] [Mul A] [One A] [Norm A]
    [Add B] [SMul ℝ B] [Mul B] [One B] (nsq : B → ℝ) (φ : A → B) : Prop where
  bijective : Function.Bijective φ
  map_add : ∀ x y, φ (x + y) = φ x + φ y
  map_smul : ∀ (r : ℝ) x, φ (r • x) = r • φ x
  map_mul : ∀ x y, φ (x * y) = φ x * φ y
  map_one : φ 1 = 1
  norm_sq : ∀ x, ‖x‖ ^ 2 = nsq (φ x)

/-- **The Hurwitz classification, as a hypothesis.** Hard direction imported; see the module
header. A `Prop`, not an axiom: nothing in the tree asserts it. -/
def HurwitzClassification : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [Mul A] [One A]
    [FiniteDimensional ℝ A] [IsAbsoluteValuedAlgebra A],
    (Module.finrank ℝ A = 1 ∧ ∃ φ : A → ℝ, IsIsometricAlgebraIso nsq₀ φ) ∨
    (Module.finrank ℝ A = 2 ∧ ∃ φ : A → Cx, IsIsometricAlgebraIso nsq₁ φ) ∨
    (Module.finrank ℝ A = 4 ∧ ∃ φ : A → Hq, IsIsometricAlgebraIso nsq₂ φ) ∨
    (Module.finrank ℝ A = 8 ∧ ∃ φ : A → Oc, IsIsometricAlgebraIso nsq₃ φ)

/-! ## Consequences, each conditional on the hypothesis -/

/-- Conditional on `h`: the dimension is `1`, `2`, `4` or `8`. -/
theorem dimension_mem_of_hurwitz (h : HurwitzClassification)
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [Mul A] [One A]
    [FiniteDimensional ℝ A] [IsAbsoluteValuedAlgebra A] :
    Module.finrank ℝ A ∈ ({1, 2, 4, 8} : Finset ℕ) := by
  rcases h A with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> simp [hd]

/-- The arithmetic behind the classical Green–Schwarz dimensions. -/
theorem hurwitz_dimensions_arith :
    (({1, 2, 4, 8} : Finset ℕ).image (· + 2)) = {3, 4, 6, 10} := by decide +kernel

/-- Conditional on `h`: the classical Green–Schwarz dimension `finrank + 2` lies in
`{3, 4, 6, 10}`. Classical statement only; anomaly cancellation and `D = 10` are not part of it. -/
theorem green_schwarz_classical_dimension (h : HurwitzClassification)
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [Mul A] [One A]
    [FiniteDimensional ℝ A] [IsAbsoluteValuedAlgebra A] :
    Module.finrank ℝ A + 2 ∈ ({3, 4, 6, 10} : Finset ℕ) := by
  rw [← hurwitz_dimensions_arith]
  exact Finset.mem_image_of_mem _ (dimension_mem_of_hurwitz h A)

/-! ## The premise is inhabited, and the conclusion holds on `ℝ`, `ℂ`, `ℍ[ℝ]` -/

instance isAbsoluteValuedAlgebra_real : IsAbsoluteValuedAlgebra ℝ where
  mul_add := mul_add
  add_mul := add_mul
  smul_mul := fun r x y => by simp [mul_assoc]
  mul_smul := fun r x y => by simp [mul_left_comm]
  one_mul := one_mul
  mul_one := mul_one
  norm_mul := norm_mul
  nontrivial := ⟨1, one_ne_zero⟩

instance isAbsoluteValuedAlgebra_complex : IsAbsoluteValuedAlgebra ℂ where
  mul_add := mul_add
  add_mul := add_mul
  smul_mul := fun r x y => smul_mul_assoc r x y
  mul_smul := fun r x y => mul_smul_comm r x y
  one_mul := one_mul
  mul_one := mul_one
  norm_mul := norm_mul
  nontrivial := ⟨1, one_ne_zero⟩

instance isAbsoluteValuedAlgebra_quaternion : IsAbsoluteValuedAlgebra (Quaternion ℝ) where
  mul_add := mul_add
  add_mul := add_mul
  smul_mul := fun r x y => smul_mul_assoc r x y
  mul_smul := fun r x y => mul_smul_comm r x y
  one_mul := one_mul
  mul_one := mul_one
  norm_mul := norm_mul
  nontrivial := ⟨1, one_ne_zero⟩

theorem hurwitz_conclusion_real :
    Module.finrank ℝ ℝ = 1 ∧ ∃ φ : ℝ → ℝ, IsIsometricAlgebraIso nsq₀ φ :=
  ⟨Module.finrank_self ℝ, id, ⟨Function.bijective_id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, fun x => by simp [nsq₀, sq]⟩⟩

/-- `ℂ → Cx`, the inverse of `toComplex`. -/
def fromComplex (z : ℂ) : Cx := ⟨z.re, z.im⟩

theorem hurwitz_conclusion_complex :
    Module.finrank ℝ ℂ = 2 ∧ ∃ φ : ℂ → Cx, IsIsometricAlgebraIso nsq₁ φ := by
  refine ⟨Complex.finrank_real_complex, fromComplex, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h
    have h1 := congrArg CD.fst h
    have h2 := congrArg CD.snd h
    exact Complex.ext h1 h2
  · intro q
    exact ⟨⟨q.fst, q.snd⟩, rfl⟩
  · intro x y; ext <;> simp [fromComplex]
  · intro r x; ext <;> simp [fromComplex]
  · intro x y; ext <;> simp [fromComplex] <;> ring
  · ext <;> simp [fromComplex]
  · intro x
    simp [fromComplex, nsq₁, nsq₀, Complex.sq_norm, Complex.normSq_apply]

/-- `ℍ[ℝ] → Hq`, the inverse of `toQuaternion`. -/
def fromQuaternion (q : Quaternion ℝ) : Hq := ⟨⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩⟩

theorem hurwitz_conclusion_quaternion :
    Module.finrank ℝ (Quaternion ℝ) = 4 ∧
      ∃ φ : Quaternion ℝ → Hq, IsIsometricAlgebraIso nsq₂ φ := by
  refine ⟨Quaternion.finrank_eq_four, fromQuaternion, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h
    have h1 := congrArg (fun z : Hq => z.fst.fst) h
    have h2 := congrArg (fun z : Hq => z.fst.snd) h
    have h3 := congrArg (fun z : Hq => z.snd.fst) h
    have h4 := congrArg (fun z : Hq => z.snd.snd) h
    simp only [fromQuaternion] at h1 h2 h3 h4
    ext <;> assumption
  · intro q
    exact ⟨⟨q.fst.fst, q.fst.snd, q.snd.fst, q.snd.snd⟩, rfl⟩
  · intro x y; ext <;> simp [fromQuaternion]
  · intro r x; ext <;> simp [fromQuaternion]
  · intro x y; ext <;> simp [fromQuaternion] <;> ring
  · ext <;> simp [fromQuaternion]
  · intro x
    have := Quaternion.normSq_eq_norm_mul_self x
    simp only [fromQuaternion, nsq₂, nsq₁, nsq₀]
    rw [sq, ← this, Quaternion.normSq_def']
    ring

end GppCayleyDickson

open GppCayleyDickson in
#print axioms dimension_mem_of_hurwitz
open GppCayleyDickson in
#print axioms green_schwarz_classical_dimension
open GppCayleyDickson in
#print axioms hurwitz_dimensions_arith
open GppCayleyDickson in
#print axioms hurwitz_conclusion_real
open GppCayleyDickson in
#print axioms hurwitz_conclusion_complex
open GppCayleyDickson in
#print axioms hurwitz_conclusion_quaternion
