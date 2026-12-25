import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# Character completeness for finite abelian groups (Google80 next kill)

The finite-abelian / finite-quotient-of-`K¹` dual, assembled as one package:

* **Counting completeness**: there are exactly as many complex characters as
  group elements (`card_dual_eq`), so no character is missing and none is
  redundant.
* **Separation**: characters separate points (`separates_points`), the finite
  analogue of "`K¹` characters separate points of the norm-one idele class
  group" — for a finite quotient this is a theorem, not an assumption.
* **Fourier inversion**: every function is the explicit finite superposition
  of characters (`fourier_inversion`), with the orthogonality relation in
  both directions (`sum_char_apply`, `sum_apply_char`).
* **Double dual**: `G ≃+ AddChar (AddChar G ℂ) ℂ` (`double_dual`), i.e. the
  finite Pontryagin reflexivity that the `K¹` duality generalises.

Scope, exactly: `G` is a finite additive commutative group.  This is the
complete finite core.  The locally compact statement for `K¹` itself
(continuity, Haar measure, the identification of the dual of `K¹` with
itself) is *not* claimed here; what is proved is that every finite quotient
model of it has a complete, separating, reflexive character theory with
explicit inversion.
-/

namespace GppGoogle80.CharacterCompleteness

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Fourier coefficient of `f` at the character `ψ`, with the inverse
character as kernel (equal to the complex conjugate kernel, see
`fourierCoeff_eq_conj`). -/
noncomputable def fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ b : G, (ψ b)⁻¹ * f b

/-- Characters take values on the unit circle, so the inverse kernel is the
conjugate kernel. -/
theorem fourierCoeff_eq_conj (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff f ψ = ∑ b : G, (starRingEnd ℂ) (ψ b) * f b := by
  unfold fourierCoeff
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [← AddChar.inv_apply_eq_conj]

/-- **Counting completeness**: the dual group has exactly `|G|` characters. -/
theorem card_dual_eq :
    Fintype.card (AddChar G ℂ) = Fintype.card G := by
  have h := Module.finrank_eq_nat_card_basis (AddChar.complexBasis G)
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] at h
  exact h.symm

/-- **Separation**: distinct points of `G` are separated by some character.
Equivalently, a point killed by every character is zero. -/
theorem separates_points {a b : G} (h : a ≠ b) :
    ∃ ψ : AddChar G ℂ, ψ a ≠ ψ b := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero).mpr hsub
  refine ⟨ψ, fun heq => hψ ?_⟩
  rw [AddChar.map_sub_eq_div, heq, div_self]
  exact fun hb0 => by
    have := ψ.norm_apply b
    rw [hb0, norm_zero] at this
    exact one_ne_zero this.symm

theorem eq_zero_of_forall_char_eq_one {a : G}
    (h : ∀ ψ : AddChar G ℂ, ψ a = 1) : a = 0 :=
  (AddChar.forall_apply_eq_zero).mp h

/-- Orthogonality, summed over the dual: the character sum at `a` is the
delta function at `0`, scaled by `|G|`.  This is completeness in the
`a`-variable; it fails if even one character is missing. -/
theorem sum_char_apply [DecidableEq G] (a : G) :
    ∑ ψ : AddChar G ℂ, ψ a = if a = 0 then (Fintype.card G : ℂ) else 0 :=
  AddChar.sum_apply_eq_ite a

/-- Orthogonality, summed over the group: a nontrivial character sums to
zero, the trivial character sums to `|G|`. -/
theorem sum_apply_char (ψ : AddChar G ℂ) :
    ∑ a : G, ψ a = if ψ = 0 then (Fintype.card G : ℂ) else 0 :=
  AddChar.sum_eq_ite ψ

/-- **Fourier inversion**: every function on `G` is reconstructed exactly
from its character coefficients.  Together with `card_dual_eq` this says the
characters form a basis of `G → ℂ` with the explicit dual basis above. -/
theorem fourier_inversion [DecidableEq G] (f : G → ℂ) (a : G) :
    f a = (Fintype.card G : ℂ)⁻¹ *
      ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ a := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  rw [eq_inv_mul_iff_mul_eq₀ hcard]
  unfold fourierCoeff
  have hterm : ∀ b : G,
      (∑ ψ : AddChar G ℂ, ((ψ b)⁻¹ * f b) * ψ a)
        = f b * (if a - b = 0 then (Fintype.card G : ℂ) else 0) := by
    intro b
    rw [← AddChar.sum_apply_eq_ite (a - b), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [AddChar.map_sub_eq_div]
    ring
  calc (Fintype.card G : ℂ) * f a
      = ∑ b : G, f b * (if a - b = 0 then (Fintype.card G : ℂ) else 0) := by
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro b _ hb
          have hne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
          simp [hne]
        · simp
    _ = ∑ b : G, ∑ ψ : AddChar G ℂ, ((ψ b)⁻¹ * f b) * ψ a :=
        Finset.sum_congr rfl (fun b _ => (hterm b).symm)
    _ = ∑ ψ : AddChar G ℂ, (∑ b : G, (ψ b)⁻¹ * f b) * ψ a := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [Finset.sum_mul]

/-- The delta function at `a` expanded in characters: completeness stated
as a resolution of the identity. -/
theorem delta_expansion [DecidableEq G] (a b : G) :
    (if b = a then (1 : ℂ) else 0)
      = (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, (ψ a)⁻¹ * ψ b := by
  have h := fourier_inversion (fun x => if x = a then (1 : ℂ) else 0) b
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  unfold fourierCoeff
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- **Double dual / finite Pontryagin reflexivity**: `G` is canonically its
own double dual.  This is the finite statement whose locally compact
generalisation is Pontryagin duality for `K¹`. -/
noncomputable def double_dual : G ≃+ AddChar (AddChar G ℂ) ℂ :=
  AddChar.doubleDualEquiv

theorem double_dual_apply (a : G) (ψ : AddChar G ℂ) :
    double_dual a ψ = ψ a := rfl

/-- The package, stated once: counting, separation, inversion, reflexivity.
Any finite quotient of `K¹` (ray-class type quotient) satisfies all four. -/
theorem completeness_package [DecidableEq G] :
    Fintype.card (AddChar G ℂ) = Fintype.card G
      ∧ (∀ a : G, (∀ ψ : AddChar G ℂ, ψ a = 1) → a = 0)
      ∧ (∀ (f : G → ℂ) (a : G),
          f a = (Fintype.card G : ℂ)⁻¹ *
            ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ a)
      ∧ Function.Bijective (double_dual : G → AddChar (AddChar G ℂ) ℂ) :=
  ⟨card_dual_eq, fun _ h => eq_zero_of_forall_char_eq_one h,
    fourier_inversion, double_dual.bijective⟩

end GppGoogle80.CharacterCompleteness
