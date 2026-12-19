import GppVerify.RiemannHypothesis.HaarSewingIdentification

/-!
# The one-flow premise is Item 2 restated

`HaarSewingIdentification` proves that if the prime eigenvalues are the values
`α p = χ (log p)` of one continuous unitary character `χ` of the archimedean flow, then
`α` has global compatibility (`GlobalCompat α τ`). This module records the converse, so the
two statements are one statement:

* `globalCompat_iff_continuous_flow_character`: `∃ τ, GlobalCompat α τ` holds exactly when
  `α p = χ (log p)` for a continuous unitary character `χ` of the flow.
* `globalCompat_archTrivial_iff_one`: levels 2 and 3 together hold exactly when `α p = 1`
  at every prime.

Content. The classification of continuous unitary characters (`χ t = exp (i τ t)`) is the
mathematical content of the forward direction and lives in `HaarSewingIdentification`; the
converse is the evident character `t ↦ exp (i τ t)`. The one-flow premise therefore
states Item 2 in the language of the flow, with the same strength. The sewing identification
is completed by three further inputs: the intertwiner `W` that identifies finite prime
decimation with `U (log p)` on all of `ℝ` and carries the continuity of the flow to the
finite fibre, the `e_corr` fiber identification, and reality (`τ = 0`) as its own input.

Sign convention. `HaarSewingIdentification.flow t f x = f (x + t)`, which is
`GppSewingFormSpec.U (-t)` (there `U a f y = f (y - a)`).
-/

namespace GppHaarSewingEquivalence

open GppSewingFormSpec

/-- The character `t ↦ exp (i τ t)` is a continuous unitary character of the flow. -/
theorem expChar_continuous_unitary (τ : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ))) ∧
      (∀ s t : ℝ, Complex.exp (Complex.I * ((τ * (s + t) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((τ * s : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ))) ∧
      (∀ t : ℝ, ‖Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ))‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · intro s t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro t
    exact Complex.norm_exp_I_mul_ofReal _

/-- **Item 2 restated.** Global compatibility holds exactly when the prime eigenvalues are the
values at `log p` of one continuous unitary character of the archimedean flow. -/
theorem globalCompat_iff_continuous_flow_character (α : ℕ → ℂ) :
    (∃ τ : ℝ, GlobalCompat α τ) ↔
      ∃ χ : ℝ → ℂ, Continuous χ ∧ (∀ s t : ℝ, χ (s + t) = χ s * χ t) ∧
        (∀ t : ℝ, ‖χ t‖ = 1) ∧ ∀ p : ℕ, p.Prime → α p = χ (Real.log p) := by
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨hc, ha, hn⟩ := expChar_continuous_unitary τ
    exact ⟨fun t => Complex.exp (Complex.I * ((τ * t : ℝ) : ℂ)), hc, ha, hn,
      fun p hp => h p hp⟩
  · rintro ⟨χ, hc, ha, hn, hα⟩
    exact GppHaarSewing.globalCompat_of_continuous_flow_character hc ha hn hα

/-- **Items 2 and 3 restated.** Global compatibility with `τ = 0` holds exactly when
`α p = 1` at every prime. -/
theorem globalCompat_archTrivial_iff_one (α : ℕ → ℂ) :
    (∃ τ : ℝ, GlobalCompat α τ ∧ ArchTrivial τ) ↔ ∀ p : ℕ, p.Prime → α p = 1 := by
  constructor
  · rintro ⟨τ, h2, h3⟩ p hp
    exact levels_two_three h2 h3 hp
  · intro h
    refine ⟨0, fun p hp => ?_, rfl⟩
    rw [h p hp]
    simp

end GppHaarSewingEquivalence

#print axioms GppHaarSewingEquivalence.globalCompat_iff_continuous_flow_character
#print axioms GppHaarSewingEquivalence.globalCompat_archTrivial_iff_one
