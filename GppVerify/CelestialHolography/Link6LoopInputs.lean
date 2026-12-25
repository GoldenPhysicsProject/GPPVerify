import GppVerify.CelestialHolography.Link6
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Link6 loop inputs: Capper–Duff and Adler–Bardeen as precise propositions

Stub-campaign module (2026-12-24) for the two `open_…` stubs in `Link6.lean`:

* `open_capper_duff_one_loop` — Capper–Duff (1974) / 't Hooft–Veltman (1974);
* `open_adler_bardeen_nonrenorm` — Adler–Bardeen (1969).

Classification: **(b) known theorem, formalize**.  Both are established QFT
results; what was missing in the tree was not a new idea but a typed statement
that downstream theorems can consume, instead of the single bundled
`Link6Hypothesis` conclusion.  This module writes those statements down
precisely and proves the algebraic content that follows from them:

* the exact `Q⁴/Q⁴` cancellation in the dressed propagator;
* that the self-energy is forced to be `c₄D · Q⁴/(16π²)` away from `Q = 0`;
* that Adler–Bardeen forces every finite loop sum to collapse to the one-loop
  term;
* that Capper–Duff + Adler–Bardeen + vanishing tree term *imply*
  `Link6Hypothesis`, decomposing the previously bundled input.

What this module does **not** do: prove either physics theorem.  Deriving
`CapperDuffOneLoop` or `AdlerBardeenNonrenorm` for the actual graviton
self-energy / trace anomaly requires renormalized QFT, which is not in
Mathlib and is not built here.  The two `open_… : True` stubs in `Link6.lean`
therefore stay: they now point at exact propositions, and the implication
from those propositions to link6 is kernel-checked, but the propositions
themselves remain external physics inputs, consumed as hypotheses exactly as
`Link6.lean` already consumes `link6`.
-/

namespace GppLink6LoopInputs

open Finset

/-! ## Capper–Duff: the one-loop self-energy shape -/

/-- **Capper–Duff / 't Hooft–Veltman, as a precise proposition.**

`Pi` is the (scalar coefficient of the Weyl-structure part of the) graviton
self-energy as a function of momentum scale `Q`; `c4D` is the 4D Weyl anomaly
coefficient; `oneLoop` is the one-loop celestial OPE coefficient and `kappa0`
the universal positive normalisation.  The claim has two parts:

1. the dressed propagator coefficient `Pi Q / Q⁴` is the constant
   `c4D / (16π²)` at every nonzero scale — the `Q⁴` of the self-energy
   cancelling the `Q⁴` of the two propagators exactly;
2. the resulting one-loop coefficient is `kappa0 * c4D`.

Part 1 is the 1974 computation; part 2 is its transcription into the
celestial OPE normalisation used by `Link6.lean`. -/
def CapperDuffOneLoop (Pi : ℝ → ℝ) (c4D kappa0 oneLoop : ℝ) : Prop :=
  (∀ Q : ℝ, Q ≠ 0 → Pi Q / Q ^ 4 = c4D / (16 * Real.pi ^ 2)) ∧
    oneLoop = kappa0 * c4D

/-- The dressed coefficient is scale-independent: at any two nonzero scales
the `Q⁴/Q⁴` cancellation gives the same number.  This is the exact content
of "the cancellation is exact" — no running, no residual `Q` dependence. -/
theorem capperDuff_dressed_scale_independent {Pi : ℝ → ℝ} {c4D kappa0 oneLoop : ℝ}
    (h : CapperDuffOneLoop Pi c4D kappa0 oneLoop) {Q₁ Q₂ : ℝ}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    Pi Q₁ / Q₁ ^ 4 = Pi Q₂ / Q₂ ^ 4 := by
  rw [h.1 Q₁ hQ₁, h.1 Q₂ hQ₂]

/-- Capper–Duff forces the self-energy itself to be the quartic
`Pi Q = c4D * Q⁴ / (16π²)` at every nonzero scale. -/
theorem capperDuff_selfEnergy_eq {Pi : ℝ → ℝ} {c4D kappa0 oneLoop : ℝ}
    (h : CapperDuffOneLoop Pi c4D kappa0 oneLoop) {Q : ℝ} (hQ : Q ≠ 0) :
    Pi Q = c4D * Q ^ 4 / (16 * Real.pi ^ 2) := by
  have hQ4 : Q ^ 4 ≠ 0 := pow_ne_zero 4 hQ
  calc Pi Q = (Pi Q / Q ^ 4) * Q ^ 4 := (div_mul_cancel₀ _ hQ4).symm
    _ = (c4D / (16 * Real.pi ^ 2)) * Q ^ 4 := by rw [h.1 Q hQ]
    _ = c4D * Q ^ 4 / (16 * Real.pi ^ 2) := by ring

/-- Quartic homogeneity of the self-energy away from zero scale:
`Pi (tQ) = t⁴ · Pi Q`.  A direct consequence of the forced quartic shape;
any measured deviation from `t⁴` scaling at nonzero scales falsifies the
Capper–Duff shape as stated. -/
theorem capperDuff_selfEnergy_homogeneous {Pi : ℝ → ℝ} {c4D kappa0 oneLoop : ℝ}
    (h : CapperDuffOneLoop Pi c4D kappa0 oneLoop) {t Q : ℝ}
    (ht : t ≠ 0) (hQ : Q ≠ 0) :
    Pi (t * Q) = t ^ 4 * Pi Q := by
  rw [capperDuff_selfEnergy_eq h (mul_ne_zero ht hQ),
    capperDuff_selfEnergy_eq h hQ]
  ring

/-- The one-loop coefficient vanishes iff the Weyl coefficient does,
given the positive normalisation.  This is the one-loop shadow of
`GppLink6.link6_corollary`, before Adler–Bardeen is even invoked. -/
theorem capperDuff_oneLoop_eq_zero_iff {Pi : ℝ → ℝ} {c4D kappa0 oneLoop : ℝ}
    (h : CapperDuffOneLoop Pi c4D kappa0 oneLoop) (hk : 0 < kappa0) :
    oneLoop = 0 ↔ c4D = 0 := by
  rw [h.2]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact absurd h0 hk.ne'
    · exact h1
  · intro hz
    rw [hz, mul_zero]

/-! ## Adler–Bardeen: one-loop exactness -/

/-- **Adler–Bardeen non-renormalization, as a precise proposition.**

`corr n` is the `n`-loop correction to the TT OPE central charge
(`corr 1` the one-loop term).  The claim: every correction at loop order
`n ≥ 2` vanishes — the anomaly is one-loop exact. -/
def AdlerBardeenNonrenorm (corr : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → corr n = 0

/-- Under Adler–Bardeen, every finite partial loop sum from loop order `1`
to `N` (any `N ≥ 1`) collapses to the one-loop term alone.  This is the
precise sense in which higher loops cannot move the central charge. -/
theorem adlerBardeen_partial_sum {corr : ℕ → ℝ}
    (h : AdlerBardeenNonrenorm corr) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, corr n = corr 1 := by
  apply Finset.sum_eq_single 1
  · intro n hn hn1
    simp only [Finset.mem_Icc] at hn
    exact h n (by omega)
  · intro hmem
    simp only [Finset.mem_Icc] at hmem
    omega

/-- In particular the total correction through any loop order `N ≥ 2`,
written as one-loop plus the higher-loop tail, has vanishing tail. -/
theorem adlerBardeen_tail_vanishes {corr : ℕ → ℝ}
    (h : AdlerBardeenNonrenorm corr) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, corr n = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  simp only [Finset.mem_Icc] at hn
  exact h n hn.1

/-- Adler–Bardeen is falsifiable, not vacuous: a constant nonzero correction
at every loop order violates it.  (The proposition has content; it is not a
restatement of `True`.) -/
theorem not_adlerBardeen_const_one :
    ¬ AdlerBardeenNonrenorm (fun _ => (1 : ℝ)) := by
  intro h
  have := h 2 (le_refl 2)
  norm_num at this

/-- Capper–Duff is likewise falsifiable: a self-energy with the wrong
momentum power, e.g. `Pi Q = Q²`, cannot satisfy the dressed-coefficient
constancy for any choice of constants with `c4D` fixed by scale `Q = 1`
unless it also matches at `Q = 2`, which it does not. -/
theorem not_capperDuff_quadratic (c4D kappa0 oneLoop : ℝ) :
    ¬ CapperDuffOneLoop (fun Q => Q ^ 2) c4D kappa0 oneLoop := by
  intro h
  have h1 := h.1 1 (by norm_num)
  have h2 := h.1 2 (by norm_num)
  norm_num at h1 h2
  -- h1 : 1 = c4D / (16π²), h2 : 1/4 = c4D / (16π²)
  rw [← h1] at h2
  norm_num at h2

/-! ## Decomposition of link6 -/

/-- **Link6 decomposed.**  The bundled `Link6Hypothesis` of `Link6.lean`
follows from its three named ingredients separately:

* the tree-level TT OPE coefficient vanishes (`tree = 0`, Weinberg /
  Cachazo–Strominger input, already carried as a hypothesis in `Link6.lean`);
* Capper–Duff fixes the one-loop coefficient to `kappa0 * c4D`;
* Adler–Bardeen kills every higher-loop correction, so the finite loop sum
  through any order `N ≥ 1` is the one-loop term.

Here `c2D` is defined by the loop expansion itself:
`c2D = tree + ∑ n ∈ Icc 1 N, corr n` with `corr 1 = oneLoop`.  Given that
definition and the three inputs, `c2D = kappa0 * c4D` is a theorem, not a
hypothesis.  What remains external is exactly the three inputs — which is
where the two `open_…` stubs in `Link6.lean` now point. -/
theorem link6_of_loop_inputs {Pi : ℝ → ℝ} {corr : ℕ → ℝ}
    {c2D c4D kappa0 oneLoop tree : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hcd : CapperDuffOneLoop Pi c4D kappa0 oneLoop)
    (hab : AdlerBardeenNonrenorm corr)
    (htree : tree = 0)
    (hcorr1 : corr 1 = oneLoop)
    (hc2D : c2D = tree + ∑ n ∈ Finset.Icc 1 N, corr n) :
    GppLink6.Link6Hypothesis c2D kappa0 c4D := by
  show c2D = kappa0 * c4D
  rw [hc2D, htree, adlerBardeen_partial_sum hab hN, hcorr1, hcd.2, zero_add]

/-- Corollary: with the loop inputs in place, `c2D = 0 ↔ c4D = 0`
(the existing `link6_corollary`, now reached through the decomposition). -/
theorem c2D_eq_zero_iff_of_loop_inputs {Pi : ℝ → ℝ} {corr : ℕ → ℝ}
    {c2D c4D kappa0 oneLoop tree : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hk : 0 < kappa0)
    (hcd : CapperDuffOneLoop Pi c4D kappa0 oneLoop)
    (hab : AdlerBardeenNonrenorm corr)
    (htree : tree = 0)
    (hcorr1 : corr 1 = oneLoop)
    (hc2D : c2D = tree + ∑ n ∈ Finset.Icc 1 N, corr n) :
    c2D = 0 ↔ c4D = 0 :=
  GppLink6.link6_corollary hk
    (link6_of_loop_inputs hN hcd hab htree hcorr1 hc2D)

end GppLink6LoopInputs

#print axioms GppLink6LoopInputs.link6_of_loop_inputs
#print axioms GppLink6LoopInputs.adlerBardeen_partial_sum
#print axioms GppLink6LoopInputs.capperDuff_selfEnergy_homogeneous
