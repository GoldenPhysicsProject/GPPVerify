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
class, with `weilForm (autocorr f)` equal to the Bohr mean of
`‖Ψ f t‖²` for every test packet. The Bohr mean is the correct form
(Claude's kill, 2026-12-29): without covariance the literal `L²`
statement is vacuous, and with covariance it is impossible in ordinary
`L²`, because the Weil coefficient is pure-point, not absolutely
continuous. The Bohr mean is the norm of the almost-periodic plate.
Positivity is then free (`arp_of_haarIdentification`), and the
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

namespace GppBohrHaarIdentification

open MeasureTheory Filter Topology GppPoleMoments
  GppArithmeticReflection GppMeyerSpectralWeil GppWeilCrossEstimate

/-- Bohr mean of the square norm: the almost-periodic plate norm. -/
def BohrMeanSq (Ψ : (ℝ → ℝ) → ℝ → ℂ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (1 / (2 * T)) *
    ∫ t in (-T)..T, ‖Ψ f t‖ ^ 2) atTop (𝓝 L)

/-- **Haar identification**: a prime-built linear `Ψ` whose square norm
in log coordinates is the Weil value. Construction not asserted. -/
def HaarIdentification : Prop :=
  ∃ Ψ : (ℝ → ℝ) → ℝ → ℂ,
    (∀ f g : ℝ → ℝ, IsTestFunction f → IsTestFunction g →
      Ψ (f + g) = Ψ f + Ψ g) ∧
    (∀ (c : ℝ) (f : ℝ → ℝ), IsTestFunction f →
      Ψ (c • f) = (c : ℂ) • Ψ f) ∧
    ∀ f : ℝ → ℝ, IsTestFunction f →
      BohrMeanSq Ψ f (weilForm (autocorr f))

/-- Identification on the pole-killed class only. -/
def HaarIdentificationNeutral : Prop :=
  ∃ Ψ : (ℝ → ℝ) → ℝ → ℂ,
    ∀ f : ℝ → ℝ, IsTestFunction f → moment1 f = 0 → moment0 f = 0 →
      BohrMeanSq Ψ f (weilForm (autocorr f))

theorem bohrMeanSq_nonneg {Ψ : (ℝ → ℝ) → ℝ → ℂ} {f : ℝ → ℝ} {L : ℝ}
    (h : BohrMeanSq Ψ f L) : 0 ≤ L := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t _
  exact sq_nonneg ‖Ψ f t‖

/-- **Identification gives ARP**: a square norm cannot go negative. -/
theorem arp_of_haarIdentification (h : HaarIdentification) :
    ArithmeticReflectionPositivity := by
  obtain ⟨Ψ, -, -, hid⟩ := h
  intro f hf hsupp
  exact bohrMeanSq_nonneg (hid f ⟨hf, hsupp⟩)

/-- Pole-killed identification gives neutral positivity. -/
theorem neutralPositivity_of_haarIdentification_neutral
    (h : HaarIdentificationNeutral) : NeutralPositivity := by
  obtain ⟨Ψ, hid⟩ := h
  intro f hf h1 h0
  exact bohrMeanSq_nonneg (hid f hf h1 h0)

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

end GppBohrHaarIdentification

end

#print axioms GppBohrHaarIdentification.bohrMeanSq_nonneg
#print axioms GppBohrHaarIdentification.arp_of_haarIdentification
#print axioms GppBohrHaarIdentification.neutralPositivity_of_haarIdentification_neutral
#print axioms GppBohrHaarIdentification.hyperbola_invariant_indefinite_no_square
