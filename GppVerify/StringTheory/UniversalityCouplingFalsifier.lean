/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# F3: coupling variation against the §9 Universality Theorem as written

Falsifier F3 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-16, routed to
Claude Code in the entry of 2026-12-17).

## The statement under test

Theorem 9 of `why_string_theory_works_v4` (Universality of the celestial CFT) takes any
consistent four-dimensional theory `𝒯` of quantum gravity with

* (a) a well-defined S-matrix for massless particles,
* (b) a massless spin-2 particle,
* (c) the Standard Model gauge group and matter content at low energies,

and concludes that the S-matrix of `𝒯`, in the conformal primary basis, is uniquely determined and
independent of `𝒯`.

Hypothesis (c) names a gauge group and a matter content. It names no coupling. The gauge coupling
`α_s`, the Yukawa couplings, the θ-angles and the higher-derivative EFT coefficients are
parameters of the theories that (c) admits, and the tree-level gluon S-matrix depends on `α_s`.

## What is formalized

* `SMContent`, `smContent`: the data hypothesis (c) names (colour rank 3, weak rank 2, three
  generations).
* `Theory`: the data of a candidate theory at the resolution of (a)–(c): its low-energy content,
  its strong coupling `α_s > 0` and its Newton constant `G_N > 0` (the graviton of (b)). The
  S-matrix of (a) is the observable `mhv4sq`.
* `mhv4sq T s t`: the squared modulus of the colour-ordered four-gluon tree amplitude
  `A(1⁻ 2⁻ 3⁺ 4⁺)` of Parke–Taylor, `|A|² = g⁴ s² / t²` with `g² = 4π α_s`, at Mandelstam
  variables `(s, t)`. It is the squared modulus of an S-matrix element for massless particles, so
  equality of the S-matrices of two theories includes equality of this function.
* `SatisfiesHyp T`: `T.content = smContent`, hypothesis (c); (a) is carried by `mhv4sq` being
  defined for every `T`, and (b) by `G_N > 0`.
* `UniversalityAsWritten`: for every pair of theories satisfying the hypotheses, the observable
  `mhv4sq` agrees at every `(s, t)`.

## Results

* `mhv4sq_eq_of_alphaS_eq`: the observable depends on the theory only through `α_s`.
* `mhv4sq_separates`: two theories with different `α_s` have different `mhv4sq` at every
  `(s, t)` with `s ≠ 0`, `t ≠ 0`.
* `modelLow`, `modelHigh`: the Standard Model content with `α_s = 0.118` and `α_s = 0.236`, both
  satisfying (a)–(c) (`modelLow_satisfies`, `modelHigh_satisfies`).
* `mhv4sq_modelHigh`: `mhv4sq modelHigh s t = 4 · mhv4sq modelLow s t`, doubling `α_s`
  multiplies the squared amplitude by `4` at every point.
* `not_universalityAsWritten`: `UniversalityAsWritten` is false. Hypotheses (a)–(c) leave the
  S-matrix undetermined.

## Scope

The scope is the tree-level colour-ordered MHV four-gluon observable of a model pair with fixed
low-energy content. The v5 restatement of §9 (kinematic equivalence, soft/IR universality,
conditional EFT-order uniqueness with couplings fixed order by order) is a different statement;
`mhv4sq_eq_of_alphaS_eq` shows that with `α_s` fixed this observable agrees, which is the
situation the restatement addresses. The restatement stays a named hypothesis or conjecture and
has no predicate here.

Source: `why_string_theory_works_v4.tex`, Theorem "Universality of the celestial CFT"
(§ The Universality Theorem), hypotheses (a)–(c).
-/

namespace GppUniversalityFalsifier

/-- The low-energy data named by hypothesis (c): the rank of the strong factor `SU(N_c)`, the rank
of the weak factor `SU(N_w)`, and the number of fermion generations. -/
structure SMContent where
  nColour : ℕ
  nWeak : ℕ
  nGen : ℕ
  deriving DecidableEq

/-- The Standard Model content: `SU(3) × SU(2) × U(1)` with three generations. -/
def smContent : SMContent := ⟨3, 2, 3⟩

/-- A candidate theory at the resolution of hypotheses (a)–(c) plus the couplings those
hypotheses leave open: its low-energy content, its strong coupling `α_s`, and the Newton constant
`G_N` of the graviton in (b). -/
structure Theory where
  content : SMContent
  alphaS : ℝ
  newtonG : ℝ
  alphaS_pos : 0 < alphaS
  newtonG_pos : 0 < newtonG

/-- The square of the gauge coupling, `g² = 4π α_s`. -/
noncomputable def gSq (T : Theory) : ℝ := 4 * Real.pi * T.alphaS

/-- The squared modulus of the colour-ordered four-gluon tree amplitude `A(1⁻ 2⁻ 3⁺ 4⁺)`
(Parke–Taylor) at Mandelstam variables `(s, t)`: `|A|² = g⁴ · s² / t²`. -/
noncomputable def mhv4sq (T : Theory) (s t : ℝ) : ℝ := gSq T ^ 2 * (s ^ 2 / t ^ 2)

/-- Hypothesis (c): the theory reproduces the Standard Model content at low energies. -/
def SatisfiesHyp (T : Theory) : Prop := T.content = smContent

/-- The Universality Theorem as written, at the level of the four-gluon observable: any two
theories satisfying (a)–(c) have the same S-matrix element. -/
def UniversalityAsWritten : Prop :=
  ∀ T T' : Theory, SatisfiesHyp T → SatisfiesHyp T' → ∀ s t : ℝ, mhv4sq T s t = mhv4sq T' s t

/-- The squared coupling is positive. -/
theorem gSq_pos (T : Theory) : 0 < gSq T := by
  unfold gSq
  have := T.alphaS_pos
  have := Real.pi_pos
  positivity

/-- The observable depends on the theory only through `α_s`. -/
theorem mhv4sq_eq_of_alphaS_eq (T T' : Theory) (h : T.alphaS = T'.alphaS) (s t : ℝ) :
    mhv4sq T s t = mhv4sq T' s t := by
  unfold mhv4sq gSq
  rw [h]

/-- Two theories with different strong couplings have different four-gluon amplitudes at every
point `(s, t)` with `s ≠ 0` and `t ≠ 0`. -/
theorem mhv4sq_separates (T T' : Theory) (h : T.alphaS ≠ T'.alphaS) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) : mhv4sq T s t ≠ mhv4sq T' s t := by
  intro heq
  have hc : 0 < s ^ 2 / t ^ 2 := by positivity
  unfold mhv4sq at heq
  have h1 : gSq T ^ 2 = gSq T' ^ 2 := mul_right_cancel₀ hc.ne' heq
  have h2 : gSq T = gSq T' :=
    (pow_left_inj₀ (gSq_pos T).le (gSq_pos T').le (by norm_num)).mp h1
  unfold gSq at h2
  have hpi : (4 * Real.pi) ≠ 0 := by
    have := Real.pi_pos
    positivity
  exact h (mul_left_cancel₀ hpi h2)

/-- The Standard Model content with `α_s = 0.118`. -/
noncomputable def modelLow : Theory where
  content := smContent
  alphaS := 118 / 1000
  newtonG := 1
  alphaS_pos := by norm_num
  newtonG_pos := by norm_num

/-- The Standard Model content with `α_s = 0.236`. -/
noncomputable def modelHigh : Theory where
  content := smContent
  alphaS := 236 / 1000
  newtonG := 1
  alphaS_pos := by norm_num
  newtonG_pos := by norm_num

theorem modelLow_satisfies : SatisfiesHyp modelLow := rfl

theorem modelHigh_satisfies : SatisfiesHyp modelHigh := rfl

/-- Doubling `α_s` multiplies the squared amplitude by `4` at every point. -/
theorem mhv4sq_modelHigh (s t : ℝ) : mhv4sq modelHigh s t = 4 * mhv4sq modelLow s t := by
  unfold mhv4sq gSq modelHigh modelLow
  simp only
  ring

/-- The model pair is separated at the physical point `s = 1`, `t = -1`. -/
theorem modelPair_separated : mhv4sq modelLow 1 (-1) ≠ mhv4sq modelHigh 1 (-1) := by
  apply mhv4sq_separates
  · simp only [modelLow, modelHigh]; norm_num
  · norm_num
  · norm_num

/-- The Universality Theorem as written is false: hypotheses (a)–(c) leave the S-matrix
undetermined, because two theories with the Standard Model content and different `α_s` satisfy
them and have different four-gluon amplitudes. -/
theorem not_universalityAsWritten : ¬ UniversalityAsWritten := by
  intro hU
  exact modelPair_separated (hU modelLow modelHigh modelLow_satisfies modelHigh_satisfies 1 (-1))

#print axioms gSq_pos
#print axioms mhv4sq_eq_of_alphaS_eq
#print axioms mhv4sq_separates
#print axioms mhv4sq_modelHigh
#print axioms modelPair_separated
#print axioms not_universalityAsWritten

end GppUniversalityFalsifier
