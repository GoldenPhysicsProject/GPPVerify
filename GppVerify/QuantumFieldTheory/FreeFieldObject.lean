/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.QuantumFieldTheory.CARFockVacuum
import GppVerify.QuantumFieldTheory.WickBridge
import Mathlib.Tactic

/-!
# The free field as one object: branch span 1

The trunk spans link by import; here they link by theorem. One module
stating the free field's structure across the spans, exact hypotheses:

* `free_field_vacuum` — the CAR/Fock vacuum (span 3) is annihilated by
  every mode and is the unique such vector up to scale.
* `free_field_euclidean_two_point` — the Euclidean two-point kernel across
  the reflection plane (span 4) is reflection positive: the reflected
  pairing of positive-time test data is a squared norm, hence nonnegative.
* `free_field_lorentzian_reading` — the same kernel Wick-rotated (span 5)
  is the Lorentzian evolution phase of norm one, a group in time.
* `free_field_object` — the three statements as one conjunction: vacuum,
  Euclidean reflection positivity, Lorentzian unitarity. This is the free
  field object the branches hang from.

Scope: the connection here is at statement level — vacuum, two-point
form, and phase are proved about the same free kernel and modes. The
derivation of the two-point function from the Fock vacuum expectation
is branch span 2, `VacuumTwoPoint.lean`.
-/

namespace GppFreeFieldObject

open Complex Finset

/-- The vacuum sector: annihilated by every mode, unique up to scale. -/
theorem free_field_vacuum {n : ℕ} :
    (∀ i : Fin n, GppCARFock.annihilate i GppCARFock.vacuum = 0) ∧
    ∀ f : Finset (Fin n) → ℂ,
      (∀ i : Fin n, GppCARFock.annihilate i f = 0) →
      f = fun s => f ∅ * GppCARFock.vacuum s :=
  ⟨fun i => GppCARFock.annihilate_vacuum i,
   fun _ hf => GppCARFock.vacuum_unique hf⟩

/-- The Euclidean two-point structure: reflection positivity of the free
kernel across the plane. -/
theorem free_field_euclidean_two_point {m : ℕ} (t : Fin m → ℝ)
    (c : Fin m → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ)).re :=
  GppReflectionPositivity.free_field_reflection_positivity t c

/-- The Lorentzian reading: Wick-rotated kernel is a unitary group in
time, inverse by time reversal. -/
theorem free_field_lorentzian_reading (mass t : ℝ) :
    ‖GppWickBridge.kernel mass (Complex.I * t)‖ = 1 ∧
    GppWickBridge.kernel mass (Complex.I * t) *
      GppWickBridge.kernel mass (Complex.I * (-t)) = 1 :=
  ⟨GppWickBridge.lorentzian_unitary mass t,
   (GppWickBridge.lorentzian_group mass t t).2⟩

/-- **The free field object.** Vacuum uniqueness, Euclidean reflection
positivity, and Lorentzian unitarity in one statement — spans 3, 4, 5
linked by theorem. -/
theorem free_field_object {n m : ℕ} (t : Fin m → ℝ) (c : Fin m → ℂ)
    (mass time : ℝ) :
    ((∀ i : Fin n, GppCARFock.annihilate i GppCARFock.vacuum = 0) ∧
     ∀ f : Finset (Fin n) → ℂ,
       (∀ i : Fin n, GppCARFock.annihilate i f = 0) →
       f = fun s => f ∅ * GppCARFock.vacuum s) ∧
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
      (Real.exp (-(t i + t j)) : ℂ)).re ∧
    ‖GppWickBridge.kernel mass (Complex.I * time)‖ = 1 :=
  ⟨free_field_vacuum, free_field_euclidean_two_point t c,
   GppWickBridge.lorentzian_unitary mass time⟩

end GppFreeFieldObject

#print axioms GppFreeFieldObject.free_field_vacuum
#print axioms GppFreeFieldObject.free_field_euclidean_two_point
#print axioms GppFreeFieldObject.free_field_lorentzian_reading
#print axioms GppFreeFieldObject.free_field_object
