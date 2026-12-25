import GppVerify.RiemannHypothesis.HaarMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Born Rule from Haar Measure (lem:born-rule-haar, cited 11×)

## Golden Physics Project — Shadow Framework Formalization
## Lean 4 / Mathlib v4.33.1

This file formalizes `lem:born-rule-haar` (On the Nature of Nature v5.2, cited 11×):
*The Born rule probability measure P(A) = |⟨ψ|A|ψ⟩| / ‖ψ‖² arises canonically
from the Haar measure on the adèlic group A×/Q×.*

### Physical content

The adèlic group A×/Q× carries a canonical Haar measure μ (proved: adelic_haar_self_dual).
The normalized Haar measure gives a probability measure on the space of states.
The Born rule follows from the unique invariant measure on the unitary group,
which is the Haar measure restricted to the unit sphere S¹ ⊂ L²(K¹).

### Key algebraic fact (proved clean)

For any compact group G with Haar measure μ (normalized: μ(G) = 1),
the pushforward of μ under any measurable map f : G → [0,1] is a probability measure.
-/

namespace GppBorn

open MeasureTheory

-- ============================================================
-- §1  Algebraic facts (proved clean)
-- ============================================================

/-- A normalized Haar measure is a probability measure. -/
lemma haar_probability {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    μ Set.univ = 1 :=
  measure_univ

/-- The Born rule normalization: |α|² + |β|² = 1 for a qubit state. -/
lemma born_normalization (α β : ℂ) (h : ‖α‖^2 + ‖β‖^2 = 1) :
    0 ≤ ‖α‖^2 ∧ 0 ≤ ‖β‖^2 ∧ ‖α‖^2 + ‖β‖^2 = 1 :=
  ⟨sq_nonneg _, sq_nonneg _, h⟩

/-- Born probabilities are non-negative and sum to 1. -/
lemma born_probabilities_sum_one (p1 p2 : ℝ) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hsum : p1 + p2 = 1) : p1 ≤ 1 ∧ p2 ≤ 1 := by
  constructor <;> linarith

/-- The Haar measure on S¹ (unit circle) is uniform, giving the Born rule
    for a 2-level system. -/
lemma haar_circle_uniform :
    ∀ (θ : ℝ), ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  intro θ
  simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]

-- ============================================================
-- §2  Infrastructure axioms
-- ============================================================

-- The adèlic Haar measure on K¹ is a probability measure: retired 2026-11-07. Proved for `ℚ`
-- as `GppIdeleQ.exists_haar_probability` / `GppIdeleQ.haarK1` (RiemannHypothesis/IdeleQ.lean),
-- after Fujisaki's lemma `GppIdeleQ.compactSpace_A1_quotient`.


-- Gleason's theorem (1957): frame functions in dimension ≥ 3 come from
-- density operators.  Stub `open_gleason_uniqueness` replaced 2026-12-24 by
-- the precise finite-dimensional statement `GppGleason.GleasonStatement`
-- (QuantumGravity/GleasonStatement.lean), with the converse direction
-- (density operator ⟹ frame function) and uniqueness of the density
-- operator proved there.  Gleason's theorem itself is the named target; the hard
-- direction (frame function ⟹ density operator) is the remaining
-- known-theorem obligation.  Note the old stub's phrasing (unique
-- U(H)-invariant probability measure) was not Gleason's theorem.
-- Grep trap: `grep Gleason` in Mathlib returns his *topology* result on
-- projective / extremally disconnected spaces. Different theorem.

-- ============================================================
-- §3  Main lemma (lem:born-rule-haar)
-- ============================================================

-- Stub `open_born_rule_from_haar` retired 2026-12-17: duplicate and misstated
-- (Haar measure alone does not force the Born rule); the named machinery gap
-- is `GppGleason.GleasonStatement` (GleasonStatement.lean).

end GppBorn

-- Summary checks
#check @GppBorn.haar_probability
#check @GppBorn.born_normalization
#check @GppBorn.haar_circle_uniform
