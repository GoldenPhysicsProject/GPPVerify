/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.StringTheory.CayleyDickson
import GppVerify.RiemannHypothesis.CayleyDicksonOctonion

/-!
# Bridge between the two octonion objects in the tree

Two constructions of the octonions live in the tree:

* `GppCayleyDickson.Oc` (`GppVerify.StringTheory.CayleyDickson`), the tower `ℝ → ℂ → ℍ → 𝕆` of the
  parameter-free doubling `CD A`, with `(a, b) (c, d) = (a c - d̄ b, d a + b c̄)`;
* `GppOctonion.O8` (`GppVerify.RiemannHypothesis.CayleyDicksonOctonion`), `CD Q8 (-1)` for the
  parametrised doubling `CD A γ`, with `(a, b) (c, d) = (a c + γ d̄ b, d a + b c̄)` at `γ = -1`.

Both are pairs of pairs of pairs of reals with the same product and the same conjugation, so the
identity on coordinates is an isomorphism. This file proves it.

## Results

* `toO8 : Oc → O8` and `ofO8 : O8 → Oc`, mutually inverse (`ocEquivO8 : Oc ≃ O8`).
* `toO8_add`, `toO8_neg`, `toO8_sub`, `toO8_zero`, `toO8_mul`, `toO8_star`, `toO8_ofReal₃`:
  `toO8` preserves every operation, including the product and the conjugation.
* `n8_toO8`: `n8 (toO8 x) = nsq₃ x`. No premise beyond the equivalence is used; the two norm
  squares are the same sum of eight squared coordinates.
* `tri_o8`: the spinor trilinear `tri` over `O8 × O8` vanishes, obtained from `tri_oc` through the
  equivalence by `tri_map` (a map preserving `+`, `-`, `*`, `star` commutes with `tri`); the
  48-variable computation of `tri_oc` is used once and not repeated.
-/

namespace GppOctonion

open GppCayleyDickson

/-! ## The coordinate maps -/

/-- `Cx = CD ℝ` into the complex rung `CD ℝ (-1)` of the ladder. -/
def cxTo (x : GppCayleyDickson.Cx) : _root_.CD ℝ (-1) := ⟨x.fst, x.snd⟩

/-- `Hq` into the quaternion rung `Q8`. -/
def hqTo (x : GppCayleyDickson.Hq) : Q8 := ⟨cxTo x.fst, cxTo x.snd⟩

/-- `Oc` into `O8`. -/
def toO8 (x : GppCayleyDickson.Oc) : O8 := ⟨hqTo x.fst, hqTo x.snd⟩

/-- The inverse map, `O8` into `Oc`. -/
def ofO8 (x : O8) : GppCayleyDickson.Oc :=
  ⟨⟨⟨x.fst.fst.fst, x.fst.fst.snd⟩, ⟨x.fst.snd.fst, x.fst.snd.snd⟩⟩,
    ⟨⟨x.snd.fst.fst, x.snd.fst.snd⟩, ⟨x.snd.snd.fst, x.snd.snd.snd⟩⟩⟩

theorem ofO8_toO8 (x : GppCayleyDickson.Oc) : ofO8 (toO8 x) = x := rfl

theorem toO8_ofO8 (x : O8) : toO8 (ofO8 x) = x := rfl

/-- The identity on coordinates, as an equivalence of types. -/
def ocEquivO8 : GppCayleyDickson.Oc ≃ O8 where
  toFun := toO8
  invFun := ofO8
  left_inv := ofO8_toO8
  right_inv := toO8_ofO8

theorem toO8_injective : Function.Injective toO8 := ocEquivO8.injective

theorem toO8_bijective : Function.Bijective toO8 := ocEquivO8.bijective

/-! ## `toO8` preserves every operation -/

theorem toO8_add (x y : GppCayleyDickson.Oc) : toO8 (x + y) = toO8 x + toO8 y := rfl

theorem toO8_neg (x : GppCayleyDickson.Oc) : toO8 (-x) = -toO8 x := rfl

theorem toO8_sub (x y : GppCayleyDickson.Oc) : toO8 (x - y) = toO8 x - toO8 y := rfl

theorem toO8_zero : toO8 (0 : GppCayleyDickson.Oc) = 0 := rfl

set_option maxHeartbeats 4000000 in
theorem toO8_star (x : GppCayleyDickson.Oc) : toO8 (star x) = star (toO8 x) := by
  ext <;> simp [toO8, hqTo, cxTo, star_trivial]

set_option maxHeartbeats 4000000 in
theorem toO8_mul (x y : GppCayleyDickson.Oc) : toO8 (x * y) = toO8 x * toO8 y := by
  ext <;> simp [toO8, hqTo, cxTo, star_trivial] <;> ring

theorem toO8_ofReal₃ (r : ℝ) : toO8 (ofReal₃ r) = ofReal8 r := rfl

/-- The norm squares agree. -/
theorem n8_toO8 (x : GppCayleyDickson.Oc) : n8 (toO8 x) = nsq₃ x := by
  simp [n8, toO8, hqTo, cxTo, nsq₃, nsq₂, nsq₁, nsq₀, sq]
  ring

/-! ## `tri` commutes with operation-preserving maps -/

section triMap

variable {A B : Type} [Add A] [Sub A] [Mul A] [Star A] [Add B] [Sub B] [Mul B] [Star B]
  (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y) (hsub : ∀ x y, f (x - y) = f x - f y)
  (hmul : ∀ x y, f (x * y) = f x * f y) (hstar : ∀ x, f (star x) = star (f x))

include hadd hsub hmul hstar in
theorem brk_map (ψ φ χ : A × A) :
    brk (Prod.map f f ψ) (Prod.map f f φ) (Prod.map f f χ) = Prod.map f f (brk ψ φ χ) := by
  simp [brk, hadd, hsub, hmul, hstar]

include hadd hsub hmul hstar in
theorem tri_map (ψ φ χ : A × A) :
    tri (Prod.map f f ψ) (Prod.map f f φ) (Prod.map f f χ) = Prod.map f f (tri ψ φ χ) := by
  simp [tri, brk_map f hadd hsub hmul hstar, hadd]

end triMap

/-- The spinor trilinear vanishes over `O8`, by `tri_oc` through the equivalence. -/
theorem tri_o8 (ψ φ χ : O8 × O8) : tri ψ φ χ = (0, 0) := by
  have key := tri_map toO8 toO8_add toO8_sub toO8_mul toO8_star
    (Prod.map ofO8 ofO8 ψ) (Prod.map ofO8 ofO8 φ) (Prod.map ofO8 ofO8 χ)
  rw [tri_oc] at key
  have h1 : ∀ p : O8 × O8, Prod.map toO8 toO8 (Prod.map ofO8 ofO8 p) = p := fun p => rfl
  rw [h1, h1, h1] at key
  simpa [toO8_zero] using key

#print axioms toO8_add
#print axioms toO8_star
#print axioms toO8_mul
#print axioms toO8_ofReal₃
#print axioms n8_toO8
#print axioms tri_map
#print axioms tri_o8

end GppOctonion
