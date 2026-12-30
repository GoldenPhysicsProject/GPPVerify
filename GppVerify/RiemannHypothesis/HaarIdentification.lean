/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.RiemannHypothesis.WeilCrossEstimate
import Mathlib.Tactic

/-!
# Haar identification: the statement, and what invariance alone cannot do

Daniel's proposition (2026-12-29): Haar measure compactifies infinity.
In log coordinates Haar `dx/x` is `dt`, dilation is translation, and
the shadow inversion is `t ↦ -t`; zero and infinity carry the same
weight and the two ends sew shut. The exact statement:

`HaarIdentification`: there is a map `Ψ`, built from primes,
archimedean, and pole data only with no zeros input, linear on the test
class, with `weilForm (autocorr f) = ∫ ‖Ψ f t‖² dt` for every test
packet. Positivity is then free (`arp_of_haarIdentification`), and the
pole-killed version gives neutral positivity
(`neutralPositivity_of_haarIdentification_neutral`).

The construction of `Ψ` is the named obligation. Taking
`Ψ` as an abstract square root of the archimedean-minus-prime operator
assumes the positivity it is meant to prove — that is GNS, not a
construction. Haar invariance alone cannot supply it:
`hyperbola_invariant_indefinite_no_square` exhibits a form invariant
under the hyperbola scaling `(x, y) ↦ (e^{t/2} x, e^{-t/2} y)` and the
swap, yet indefinite, hence no square-norm representation. The shifted
control `F_θ` is the arithmetic instance of the same obstruction. The
construction obligation is an explicit factorization from prime data;
the identification on the pole-killed class and the extension across
the pole quotient (diagonal infima zero by escape) are its two halves.
-/

noncomputable section

namespace GppHaarIdentification

open MeasureTheory GppPoleMoments GppArithmeticReflection
  GppMeyerSpectralWeil GppWeilCrossEstimate

/-- **Haar identification**: a prime-built linear `Ψ` whose square norm
in log coordinates is the Weil value. Construction not asserted. -/
def HaarIdentification : Prop :=
  ∃ Ψ : (ℝ → ℝ) → ℝ → ℂ,
    (∀ f g : ℝ → ℝ, IsTestFunction f → IsTestFunction g →
      Ψ (f + g) = Ψ f + Ψ g) ∧
    (∀ (c : ℝ) (f : ℝ → ℝ), IsTestFunction f →
      Ψ (c • f) = (c : ℂ) • Ψ f) ∧
    ∀ f : ℝ → ℝ, IsTestFunction f →
      weilForm (autocorr f) = ∫ t : ℝ, ‖Ψ f t‖ ^ 2

/-- Identification on the pole-killed class only. -/
def HaarIdentificationNeutral : Prop :=
  ∃ Ψ : (ℝ → ℝ) → ℝ → ℂ,
    ∀ f : ℝ → ℝ, IsTestFunction f → moment1 f = 0 → moment0 f = 0 →
      weilForm (autocorr f) = ∫ t : ℝ, ‖Ψ f t‖ ^ 2

theorem integral_norm_sq_nonneg (Ψ : (ℝ → ℝ) → ℝ → ℂ) (f : ℝ → ℝ) :
    0 ≤ ∫ t : ℝ, ‖Ψ f t‖ ^ 2 :=
  integral_nonneg fun t => sq_nonneg ‖Ψ f t‖

/-- **Identification gives ARP**: a square norm cannot go negative. -/
theorem arp_of_haarIdentification (h : HaarIdentification) :
    ArithmeticReflectionPositivity := by
  obtain ⟨Ψ, -, -, hid⟩ := h
  intro f hf hsupp
  rw [hid f ⟨hf, hsupp⟩]
  exact integral_norm_sq_nonneg Ψ f

/-- Pole-killed identification gives neutral positivity. -/
theorem neutralPositivity_of_haarIdentification_neutral
    (h : HaarIdentificationNeutral) : NeutralPositivity := by
  obtain ⟨Ψ, hid⟩ := h
  intro f hf h1 h0
  rw [hid f hf h1 h0]
  exact integral_norm_sq_nonneg Ψ f

/-- **Invariance alone is insufficient**: the hyperbola-invariant,
swap-invariant form `x * y` is indefinite, so it has no square-norm
representation. Haar invariance must be supplemented by prime
arithmetic; the shifted control is the arithmetic instance. -/
theorem hyperbola_invariant_indefinite_no_square :
    (∀ t x y : ℝ, (Real.exp (t / 2) * x) * (Real.exp (-t / 2) * y)
      = x * y) ∧
    (∀ x y : ℝ, y * x = x * y) ∧
    ¬ ∃ Ψ : ℝ × ℝ → ℝ → ℂ, ∀ p : ℝ × ℝ,
      p.1 * p.2 = ∫ t : ℝ, ‖Ψ p t‖ ^ 2 := by
  refine ⟨fun t x y => ?_, fun x y => mul_comm y x, ?_⟩
  · have h : (Real.exp (t / 2) * x) * (Real.exp (-t / 2) * y)
        = (Real.exp (t / 2) * Real.exp (-t / 2)) * (x * y) := by ring
    rw [h, ← Real.exp_add, show t / 2 + -t / 2 = (0 : ℝ) by ring]
    simp
  · rintro ⟨Ψ, hid⟩
    have h := hid (1, -1)
    simp at h
    have hnn : 0 ≤ ∫ t : ℝ, ‖Ψ (1, -1) t‖ ^ 2 :=
      integral_nonneg fun t => sq_nonneg ‖Ψ (1, -1) t‖
    linarith

end GppHaarIdentification

end

#print axioms GppHaarIdentification.arp_of_haarIdentification
#print axioms GppHaarIdentification.neutralPositivity_of_haarIdentification_neutral
#print axioms GppHaarIdentification.hyperbola_invariant_indefinite_no_square
