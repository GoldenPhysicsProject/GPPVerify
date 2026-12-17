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
* the Baez–Huerta spinor trilinear `tri = 0` at all four levels (`tri_real`, `tri_cx`, `tri_hq`,
  `tri_oc`), and the real-part associator identity `Re((xy)z) = Re(x(yz))` under its own name
  (`re_assoc_*`); `tri` is *not* the real-part identity;
* the associator of `𝕆` is alternating (`assoc_swap_left_oc`, `assoc_swap_right_oc`);
* `nsq x = 0 → x = 0` (`nsq_eq_zero_*`) and `ofReal 1` is a two-sided unit (`ofReal_one_mul_*`,
  `mul_ofReal_one_*`) at each doubled level; together with `mul_star_self_*` and `nsq_mul_*` these
  are the composition-algebra statements.

## The definition of `tri`

For spinors `ψ, φ, χ ∈ 𝕂²` (`𝕂 × 𝕂`), set `Aᵢⱼ = ψᵢ conj(φⱼ) + φᵢ conj(ψⱼ)` and `tr A = A₀₀ + A₁₁`.
The trace-reversed bracket acts by `((ψ·φ) χ)ᵢ = Σⱼ Aᵢⱼ χⱼ − (tr A) χᵢ`, every product
parenthesized as written, and
`tri ψ φ χ = (ψ·φ) χ + (φ·χ) ψ + (χ·ψ) φ`, componentwise. This is the Baez–Huerta 3-ψ's rule
(Proposition 9 and Theorem 11 of *Division algebras and supersymmetry I*, with the trace reversal
`Ã = A − (tr A)·1` of Proposition 9). The bracket without the trace reversal fails already over `ℝ`:
`no_trace_reversal_fails_real` exhibits `ψ = φ = e₁`, `χ = e₂` with value `2 e₂`. The statements
below carry the trace-reversed form.

The vanishing is a component computation. No contraction of a symmetric tensor with an
antisymmetric one is used.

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

/-! ## The real-part associator identity `Re((xy)z) = Re(x(yz))` -/

def re_assoc₀ (x y z : ℝ) : ℝ := (x * y) * z - x * (y * z)
def re_assoc₁ (x y z : Cx) : ℝ := re₁ ((x * y) * z) - re₁ (x * (y * z))
def re_assoc₂ (x y z : Hq) : ℝ := re₂ ((x * y) * z) - re₂ (x * (y * z))
def re_assoc₃ (x y z : Oc) : ℝ := re₃ ((x * y) * z) - re₃ (x * (y * z))

theorem re_assoc₀_eq_zero (x y z : ℝ) : re_assoc₀ x y z = 0 := by simp [re_assoc₀]; ring
theorem re_assoc₁_eq_zero (x y z : Cx) : re_assoc₁ x y z = 0 := by simp [re_assoc₁]; ring
theorem re_assoc₂_eq_zero (x y z : Hq) : re_assoc₂ x y z = 0 := by simp [re_assoc₂]; ring
theorem re_assoc₃_eq_zero (x y z : Oc) : re_assoc₃ x y z = 0 := by simp [re_assoc₃]; ring

/-! ## The spinor trilinear `tri` (Baez–Huerta 3-ψ's rule) -/

section spinor
variable {A : Type} [Add A] [Sub A] [Mul A] [Star A]

/-- `((ψ·φ) χ)` for the trace-reversed bracket: `Σⱼ Aᵢⱼ χⱼ − (tr A) χᵢ`. -/
def brk (ψ φ χ : A × A) : A × A :=
  ((ψ.1 * star φ.1 + φ.1 * star ψ.1) * χ.1 + (ψ.1 * star φ.2 + φ.1 * star ψ.2) * χ.2
      - ((ψ.1 * star φ.1 + φ.1 * star ψ.1) + (ψ.2 * star φ.2 + φ.2 * star ψ.2)) * χ.1,
   (ψ.2 * star φ.1 + φ.2 * star ψ.1) * χ.1 + (ψ.2 * star φ.2 + φ.2 * star ψ.2) * χ.2
      - ((ψ.1 * star φ.1 + φ.1 * star ψ.1) + (ψ.2 * star φ.2 + φ.2 * star ψ.2)) * χ.2)

/-- `tri ψ φ χ = (ψ·φ) χ + (φ·χ) ψ + (χ·ψ) φ`. -/
def tri (ψ φ χ : A × A) : A × A :=
  ((brk ψ φ χ).1 + (brk φ χ ψ).1 + (brk χ ψ φ).1,
   (brk ψ φ χ).2 + (brk φ χ ψ).2 + (brk χ ψ φ).2)

end spinor

theorem tri_real (ψ φ χ : ℝ × ℝ) : tri ψ φ χ = (0, 0) := by
  ext <;> simp [tri, brk] <;> ring

theorem tri_cx (ψ φ χ : Cx × Cx) : tri ψ φ χ = (0, 0) := by
  ext <;> simp [tri, brk] <;> ring

theorem tri_hq (ψ φ χ : Hq × Hq) : tri ψ φ χ = (0, 0) := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨⟨a5, a6⟩, ⟨a7, a8⟩⟩⟩ := ψ
  obtain ⟨⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, ⟨⟨b5, b6⟩, ⟨b7, b8⟩⟩⟩ := φ
  obtain ⟨⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩, ⟨⟨c5, c6⟩, ⟨c7, c8⟩⟩⟩ := χ
  simp only [tri, brk, CD.mul_fst, CD.mul_snd, CD.add_fst, CD.add_snd, CD.sub_fst, CD.sub_snd,
    CD.star_fst, CD.star_snd, CD.neg_fst, CD.neg_snd, star_real, CD.zero_fst, CD.zero_snd,
    Prod.mk.injEq, CD.ext_iff]
  repeat' apply And.intro
  all_goals ring

set_option maxHeartbeats 4000000 in
theorem tri_oc (ψ φ χ : Oc × Oc) : tri ψ φ χ = (0, 0) := by
  obtain ⟨⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨⟨a5, a6⟩, ⟨a7, a8⟩⟩⟩, ⟨⟨⟨a9, a10⟩, ⟨a11, a12⟩⟩, ⟨⟨a13, a14⟩, ⟨a15, a16⟩⟩⟩⟩ := ψ
  obtain ⟨⟨⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, ⟨⟨b5, b6⟩, ⟨b7, b8⟩⟩⟩, ⟨⟨⟨b9, b10⟩, ⟨b11, b12⟩⟩, ⟨⟨b13, b14⟩, ⟨b15, b16⟩⟩⟩⟩ := φ
  obtain ⟨⟨⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩, ⟨⟨c5, c6⟩, ⟨c7, c8⟩⟩⟩, ⟨⟨⟨c9, c10⟩, ⟨c11, c12⟩⟩, ⟨⟨c13, c14⟩, ⟨c15, c16⟩⟩⟩⟩ := χ
  simp only [tri, brk, CD.mul_fst, CD.mul_snd, CD.add_fst, CD.add_snd, CD.sub_fst, CD.sub_snd,
    CD.star_fst, CD.star_snd, CD.neg_fst, CD.neg_snd, star_real, CD.zero_fst, CD.zero_snd,
    Prod.mk.injEq, CD.ext_iff]
  repeat' apply And.intro
  all_goals ring

/-- The bracket without the trace reversal. -/
def brkNoTrace (ψ φ χ : ℝ × ℝ) : ℝ × ℝ :=
  ((ψ.1 * φ.1 + φ.1 * ψ.1) * χ.1 + (ψ.1 * φ.2 + φ.1 * ψ.2) * χ.2,
   (ψ.2 * φ.1 + φ.2 * ψ.1) * χ.1 + (ψ.2 * φ.2 + φ.2 * ψ.2) * χ.2)

/-- The cyclic sum without the trace reversal is not zero over `ℝ`:
`ψ = φ = (1, 0)`, `χ = (0, 1)` gives `(0, 2)`. -/
theorem no_trace_reversal_fails_real :
    ¬ ∀ ψ φ χ : ℝ × ℝ,
      (brkNoTrace ψ φ χ).1 + (brkNoTrace φ χ ψ).1 + (brkNoTrace χ ψ φ).1 = 0 ∧
      (brkNoTrace ψ φ χ).2 + (brkNoTrace φ χ ψ).2 + (brkNoTrace χ ψ φ).2 = 0 := by
  intro h
  have := (h (1, 0) (1, 0) (0, 1)).2
  norm_num [brkNoTrace] at this

/-! ## The associator of `𝕆` is alternating -/

def assoc (x y z : Oc) : Oc := (x * y) * z - x * (y * z)

set_option maxHeartbeats 4000000 in
theorem assoc_swap_left_oc (x y z : Oc) : assoc x y z = -assoc y x z := by
  ext <;> simp [assoc] <;> ring

set_option maxHeartbeats 4000000 in
theorem assoc_swap_right_oc (x y z : Oc) : assoc x y z = -assoc x z y := by
  ext <;> simp [assoc] <;> ring

/-! ## `nsq x = 0` forces `x = 0`, and `ofReal 1` is a unit -/

theorem nsq₁_nonneg (x : Cx) : 0 ≤ nsq₁ x :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
theorem nsq₂_nonneg (x : Hq) : 0 ≤ nsq₂ x := add_nonneg (nsq₁_nonneg _) (nsq₁_nonneg _)

theorem nsq_eq_zero_cx (x : Cx) (h : nsq₁ x = 0) : x = 0 := by
  simp only [nsq₁, nsq₀] at h
  ext <;> simp <;> nlinarith [mul_self_nonneg x.fst, mul_self_nonneg x.snd]

theorem nsq_eq_zero_hq (x : Hq) (h : nsq₂ x = 0) : x = 0 := by
  have a := nsq₁_nonneg x.fst
  have b := nsq₁_nonneg x.snd
  have h' : nsq₁ x.fst + nsq₁ x.snd = 0 := h
  have h1 : nsq₁ x.fst = 0 := by linarith
  have h2 : nsq₁ x.snd = 0 := by linarith
  ext <;> simp [nsq_eq_zero_cx _ h1, nsq_eq_zero_cx _ h2]

theorem nsq_eq_zero_oc (x : Oc) (h : nsq₃ x = 0) : x = 0 := by
  have a := nsq₂_nonneg x.fst
  have b := nsq₂_nonneg x.snd
  have h' : nsq₂ x.fst + nsq₂ x.snd = 0 := h
  have h1 : nsq₂ x.fst = 0 := by linarith
  have h2 : nsq₂ x.snd = 0 := by linarith
  ext <;> simp [nsq_eq_zero_hq _ h1, nsq_eq_zero_hq _ h2]

theorem ofReal_one_mul_cx (x : Cx) : ofReal₁ 1 * x = x := by ext <;> simp
theorem mul_ofReal_one_cx (x : Cx) : x * ofReal₁ 1 = x := by ext <;> simp
theorem ofReal_one_mul_hq (x : Hq) : ofReal₂ 1 * x = x := by ext <;> simp
theorem mul_ofReal_one_hq (x : Hq) : x * ofReal₂ 1 = x := by ext <;> simp
theorem ofReal_one_mul_oc (x : Oc) : ofReal₃ 1 * x = x := by ext <;> simp
theorem mul_ofReal_one_oc (x : Oc) : x * ofReal₃ 1 = x := by ext <;> simp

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
#print axioms re_assoc₃_eq_zero
open GppCayleyDickson in
#print axioms tri_real
open GppCayleyDickson in
#print axioms tri_cx
open GppCayleyDickson in
#print axioms tri_hq
open GppCayleyDickson in
#print axioms tri_oc
open GppCayleyDickson in
#print axioms no_trace_reversal_fails_real
open GppCayleyDickson in
#print axioms assoc_swap_left_oc
open GppCayleyDickson in
#print axioms assoc_swap_right_oc
open GppCayleyDickson in
#print axioms nsq_eq_zero_oc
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
