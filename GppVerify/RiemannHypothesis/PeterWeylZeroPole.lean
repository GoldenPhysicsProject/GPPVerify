/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Turbo)
-/
import GppVerify.RiemannHypothesis.FinitePeterWeyl
import GppVerify.RiemannHypothesis.DiskHaarInversion
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Peter–Weyl at the zero pole

Daniel, 2026-12-18: run Peter–Weyl on zero. The zero pole and the
infinity pole are the two charts exchanged by inversion. In the disk
coordinate `w = s / (1 - s)` the critical line is the unit circle,
the shadow is inversion `w ↦ 1 / w`, and the compact group carrying
Peter–Weyl is the unit circle with its Haar measure. Its irreducible
representations are the characters, inversion sends the character
label `ψ` to `ψ⁻¹`, and the trivial character is the zero mode fixed
by the exchange: evaluation at the zero pole and evaluation at the
infinity pole extract the same trivial-mode coefficient.

This module proves the finite-abelian form of that statement, where
Peter–Weyl is already in the tree (`FinitePeterWeyl.lean`):

* `coeff_inversion`: inverting the argument negates the
  Peter–Weyl label, `coeff (f ∘ Neg.neg) ψ = coeff f ψ⁻¹`;
* `plancherel_inversion`: the Haar norm is unchanged by inversion;
* `coeff_zero_mode_inversion`: the trivial coefficient, the zero
  mode, is fixed by inversion;
* `exists_coeff_support_eq`: Peter–Weyl alone selects no label set.
  Every finite set of characters is the exact coefficient support of
  some function, so the identification of the zero spectrum is
  precisely the extra input prime sewing must supply;
* `norm_eq_one_of_inversion_of_no_interior_zero`: the exact
  conditional content. Inversion symmetry plus no interior zero
  forces every zero onto the unit circle. Peter–Weyl decomposes the
  boundary data; the no-interior-zero (outer) statement is the
  sewing lemma.

`s = Δ` regardless. This is the mechanism layer: compactness and
Haar give the discrete label decomposition at both poles, and the
primes must sew the coefficients so that no interior zero factor
appears.
-/

open scoped BigOperators ComplexConjugate

namespace GppPeterWeylZeroPole

open GppFinitePeterWeyl MeasureTheory

variable {α : Type*} [AddCommGroup α] [Fintype α]

/-- Inversion of the argument negates the Peter–Weyl label:
the coefficient of `f ∘ Neg.neg` at `ψ` is the coefficient of `f`
at `ψ⁻¹`. This is the finite form of `U_J χ_n = χ_{-n}` for
inversion on the unit circle. -/
theorem coeff_inversion (f : α → ℂ) (ψ : AddChar α ℂ) :
    coeff (fun a => f (-a)) ψ = coeff f ψ⁻¹ := by
  unfold coeff
  symm
  refine Fintype.expect_equiv (Equiv.neg α)
    (fun a => conj (ψ⁻¹ a) * f a)
    (fun a => conj (ψ a) * f (-a)) (fun a => ?_)
  simp [Equiv.neg_apply, AddChar.inv_apply]

/-- The Haar norm is unchanged by inversion: Peter–Weyl at the
zero pole and Peter–Weyl at the infinity pole have the same
Plancherel mass. -/
theorem plancherel_inversion (f : α → ℂ) :
    𝔼 a, conj (f (-a)) * f (-a) = 𝔼 a, conj (f a) * f a := by
  symm
  refine Fintype.expect_equiv (Equiv.neg α)
    (fun a => conj (f a) * f a)
    (fun a => conj (f (-a)) * f (-a)) (fun a => ?_)
  simp [Equiv.neg_apply]

/-- The zero mode is fixed by inversion: the trivial-character
coefficient of the inverted function equals the trivial-character
coefficient of the original. Evaluation at the zero pole and
evaluation at the infinity pole extract this same coefficient. -/
theorem coeff_zero_mode_inversion (f : α → ℂ) :
    coeff (fun a => f (-a)) 1 = coeff f 1 := by
  rw [coeff_inversion, inv_one]

/-- Every character evaluates to `1` at the identity: the zero
angle of the circle group is where all Peter–Weyl labels agree,
and the trivial coefficient is the Haar average there. -/
theorem char_zero (ψ : AddChar α ℂ) : ψ 0 = 1 := by
  simp

/-- **Peter–Weyl alone selects no label set.** For every finite set
`S` of characters there is a function whose Peter–Weyl coefficient
support is exactly `S`. Compactness and Haar give the decomposition;
which labels occur, and with what coefficients, is arithmetic input.
For the zero spectrum that input is prime sewing. -/
theorem exists_coeff_support_eq (S : Finset (AddChar α ℂ)) :
    ∃ f : α → ℂ, ∀ ψ : AddChar α ℂ, coeff f ψ ≠ 0 ↔ ψ ∈ S := by
  refine ⟨fun a => ∑ ψ ∈ S, ψ a, fun ψ => ?_⟩
  have hcoeff : coeff (fun a => ∑ φ ∈ S, φ a) ψ = if ψ ∈ S then 1 else 0 := by
    unfold coeff
    have step : ∀ a : α, conj (ψ a) * (∑ φ ∈ S, φ a)
        = ∑ φ ∈ S, conj (ψ a) * φ a := fun a => Finset.mul_sum ..
    simp_rw [step]
    rw [Finset.expect_sum_comm]
    simp_rw [orth]
    by_cases hψ : ψ ∈ S
    · rw [if_pos hψ]
      rw [Finset.sum_eq_single ψ]
      · simp
      · intro φ _ hφ
        simp [Ne.symm hφ]
      · intro h
        exact absurd hψ h
    · rw [if_neg hψ]
      refine Finset.sum_eq_zero (fun φ hφ => ?_)
      have hne : ψ ≠ φ := fun h => hψ (h ▸ hφ)
      simp [hne]
  rw [hcoeff]
  by_cases hψ : ψ ∈ S <;> simp [hψ]

/-- The exact conditional content prime sewing must supply, in disk
coordinates: inversion symmetry plus no zero strictly inside the
unit circle forces every zero onto the unit circle. The exterior
case is transported to the interior by inversion, which is the
shadow. -/
theorem norm_eq_one_of_inversion_of_no_interior_zero
    {F : ℂ → ℂ}
    (hJ : ∀ w : ℂ, w ≠ 0 → F w⁻¹ = F w)
    (hOuter : ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0)
    {w : ℂ} (hw : w ≠ 0) (hFw : F w = 0) :
    ‖w‖ = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hOuter w hlt hFw
  · have hinv : ‖w⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    exact hOuter w⁻¹ hinv (by rw [hJ w hw]; exact hFw)

/-- The zero pole in disk coordinates is `s = 0`, the infinity pole
is the shadow image `s = 1`, and inversion exchanges the interior
and exterior of the unit circle. -/
theorem interior_exterior_exchange (w : ℂ) (hw : w ≠ 0) :
    ‖w‖ < 1 ↔ 1 < ‖w⁻¹‖ := by
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hw)).symm

/-- Peter–Weyl on the unit circle itself: the characters
`fourier n`, `n : ℤ`, form a Hilbert basis of `L²` of the circle
for normalized Haar measure. This is the compact group carrying
the decomposition at both poles; inversion exchanges the labels
`n` and `-n` and fixes the zero mode. -/
noncomputable def circlePeterWeylBasis (T : ℝ) [Fact (0 < T)] :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :=
  fourierBasis (T := T)

/-- The zero mode on the circle is the Haar average: evaluation at
the zero pole and evaluation at the infinity pole extract this
same coefficient in the two inverted charts. -/
theorem circle_zero_mode_eq_haar_average (T : ℝ) [Fact (0 < T)]
    (f : AddCircle T → ℂ) :
    fourierCoeff f 0 = ∫ t, f t ∂(AddCircle.haarAddCircle (T := T)) := by
  simp [fourierCoeff]

end GppPeterWeylZeroPole

#print axioms GppPeterWeylZeroPole.coeff_inversion
#print axioms GppPeterWeylZeroPole.plancherel_inversion
#print axioms GppPeterWeylZeroPole.coeff_zero_mode_inversion
#print axioms GppPeterWeylZeroPole.norm_eq_one_of_inversion_of_no_interior_zero
