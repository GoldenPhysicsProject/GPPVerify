/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from GPT/D2 note §4, audited by
Touchstone and Turbo)
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The finite-rank norm enclosure: an exact conditional sufficiency criterion

Setting of the note's §4. `E` is the `L²(I)` space, `C : E → Y` the (bounded) prime map with
`‖C‖ ≤ √t_N`, `P` the band projection (`|λ| ≤ R`), `Q` the rank-`M` Fourier–Taylor moment
operator, `nB` the `B`-energy norm. With `m = m_{L,N} > 0`, `D = D_L` and `a_R = a(R)`, the note's
inputs are

* the Fourier tail, `a_R ‖f − P f‖² ≤ E(f)`;
* the kinetic bound, `E(f) ≤ ‖f‖_B² + D ‖f‖²`;
* the `B`-lower bound, `m ‖f‖² ≤ ‖f‖_B²`;
* the Taylor/Plancherel/Hilbert–Schmidt bound, `‖P f − Q f‖² ≤ α ‖f‖²`,
  `α = α_M(L,R) = (LR/π) ((RL/2)^M / M!)²`.

From them this file proves, for `T = C B^{-1/2}`-as-`C` on the `B`-energy ball and `F = C Q`:

* **the enclosure** `‖C f − C (Q f)‖ ≤ ε_{R,M} ‖f‖_B` with
  `ε_{R,M} = √t_N [ √((1 + D/m)/a_R) + √(α_M(L,R)/m) ]` (`enclosure`);
* **the criterion**: if `‖C (Q f)‖ ≤ φ ‖f‖_B` and `φ + ε_{R,M} ≤ 1` then `‖C f‖ ≤ ‖f‖_B`
  (`criterion`), which is `OB6At(L)` in the note (`λ_max(K_{L,N}) = ‖T‖² ≤ 1`);
* **the error can be made small**: if `a_R → ∞` then for every `δ > 0` some `(R, M)` has
  `ε_{R,M} < δ` (`exists_small_enclosure`), because `α_M(L,R) → 0` as `M → ∞` at fixed `R`
  (`alphaM_tendsto_zero`).

## Scope, as filed

This is an **exact conditional finite-dimensional sufficiency criterion**: a certified bound
`‖F_{R,M}‖ + ε_{R,M} ≤ 1` would prove `OB6At(L)`. It is **not a closed certificate**: no such
certified bound is supplied here, and the note's measured self-ceiling shows the crude separate
Fourier-tail budget demands `a(R) ≈ 8248` for the first error term alone. The four inputs above are
the analytic content of the concrete operators (Fourier tail, the `E ≤ B + D` comparison, the
Taylor remainder with Plancherel and the Hilbert–Schmidt band estimate); here they are hypotheses.
The identification `‖F_{R,M}‖² = λ_max(H^{1/2} M H^{1/2})` through the moment matrices `M`, `H` is not
part of this file.
-/

open Filter Topology

noncomputable section

namespace GppEnclosure

/-- `α_M(L, R) = (L R / π) ((R L / 2)^M / M!)²`. -/
def alphaM (L R : ℝ) (M : ℕ) : ℝ :=
  L * R / Real.pi * ((R * L / 2) ^ M / (Nat.factorial M : ℝ)) ^ 2

/-- The note's error constant `ε_{R,M} = √t [ √((1 + D/m)/a_R) + √(α/m) ]`. -/
def epsilon (t D m aR α : ℝ) : ℝ :=
  Real.sqrt t * (Real.sqrt ((1 + D / m) / aR) + Real.sqrt (α / m))

theorem alphaM_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (M : ℕ) : 0 ≤ alphaM L R M := by
  unfold alphaM
  have := Real.pi_pos
  positivity

theorem alphaM_tendsto_zero (L R : ℝ) : Tendsto (alphaM L R) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (R * L / 2)).pow 2
  have h2 := h.const_mul (L * R / Real.pi)
  have e : alphaM L R = fun M : ℕ => L * R / Real.pi * ((R * L / 2) ^ M / (Nat.factorial M : ℝ)) ^ 2 := rfl
  rw [e]
  simpa using h2

section abstract

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The enclosure.** -/
theorem enclosure (C : E →L[ℝ] Y) (P Q : E →L[ℝ] E) (nB en : E → ℝ)
    {t D m aR α : ℝ} (_ht : 0 ≤ t) (hD : 0 ≤ D) (hm : 0 < m) (haR : 0 < aR) (hα : 0 ≤ α)
    (hC : ‖C‖ ≤ Real.sqrt t) (hnB : ∀ f, 0 ≤ nB f)
    (htail : ∀ f, aR * ‖f - P f‖ ^ 2 ≤ en f)
    (hkin : ∀ f, en f ≤ nB f ^ 2 + D * ‖f‖ ^ 2)
    (hlow : ∀ f, m * ‖f‖ ^ 2 ≤ nB f ^ 2)
    (htay : ∀ f, ‖P f - Q f‖ ^ 2 ≤ α * ‖f‖ ^ 2) (f : E) :
    ‖C f - C (Q f)‖ ≤ epsilon t D m aR α * nB f := by
  have hf2 : ‖f‖ ^ 2 ≤ nB f ^ 2 / m := by
    rw [le_div_iff₀ hm]; linarith [hlow f]
  have h1 : ‖f - P f‖ ≤ Real.sqrt ((1 + D / m) / aR) * nB f := by
    have hsq : ‖f - P f‖ ^ 2 ≤ (1 + D / m) / aR * nB f ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ haR]
      have := htail f
      have := hkin f
      have h3 : D * ‖f‖ ^ 2 ≤ D * (nB f ^ 2 / m) := mul_le_mul_of_nonneg_left hf2 hD
      have h4 : (1 + D / m) * nB f ^ 2 = nB f ^ 2 + D * (nB f ^ 2 / m) := by ring
      nlinarith
    calc ‖f - P f‖ = Real.sqrt (‖f - P f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + D / m) / aR * nB f ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((1 + D / m) / aR) * nB f := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hnB f)]
  have h2 : ‖P f - Q f‖ ≤ Real.sqrt (α / m) * nB f := by
    have hsq : ‖P f - Q f‖ ^ 2 ≤ α / m * nB f ^ 2 := by
      calc ‖P f - Q f‖ ^ 2 ≤ α * ‖f‖ ^ 2 := htay f
        _ ≤ α * (nB f ^ 2 / m) := mul_le_mul_of_nonneg_left hf2 hα
        _ = α / m * nB f ^ 2 := by ring
    calc ‖P f - Q f‖ = Real.sqrt (‖P f - Q f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (α / m * nB f ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (α / m) * nB f := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hnB f)]
  have hsplit : f - Q f = (f - P f) + (P f - Q f) := by abel
  calc ‖C f - C (Q f)‖ = ‖C (f - Q f)‖ := by rw [map_sub]
    _ ≤ ‖C‖ * ‖f - Q f‖ := C.le_opNorm _
    _ ≤ Real.sqrt t * ‖f - Q f‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
    _ ≤ Real.sqrt t * (Real.sqrt ((1 + D / m) / aR) * nB f + Real.sqrt (α / m) * nB f) := by
          rw [hsplit]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = epsilon t D m aR α * nB f := by unfold epsilon; ring

/-- **The sufficiency criterion.** If `‖C (Q f)‖ ≤ φ ‖f‖_B` for the finite-rank part and
`φ + ε_{R,M} ≤ 1`, then `‖C f‖ ≤ ‖f‖_B` for every `f`: the norm of the normalised two-space map is at
most `1`, i.e. `OB6At(L)` (`λ_max(K_{L,N}) ≤ 1`). A *certified* `φ` is the input this does not
supply. -/
theorem criterion (C : E →L[ℝ] Y) (P Q : E →L[ℝ] E) (nB en : E → ℝ)
    {t D m aR α φ : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) (hm : 0 < m) (haR : 0 < aR) (hα : 0 ≤ α)
    (hC : ‖C‖ ≤ Real.sqrt t) (hnB : ∀ f, 0 ≤ nB f)
    (htail : ∀ f, aR * ‖f - P f‖ ^ 2 ≤ en f)
    (hkin : ∀ f, en f ≤ nB f ^ 2 + D * ‖f‖ ^ 2)
    (hlow : ∀ f, m * ‖f‖ ^ 2 ≤ nB f ^ 2)
    (htay : ∀ f, ‖P f - Q f‖ ^ 2 ≤ α * ‖f‖ ^ 2)
    (hF : ∀ f, ‖C (Q f)‖ ≤ φ * nB f) (hsum : φ + epsilon t D m aR α ≤ 1) (f : E) :
    ‖C f‖ ≤ nB f := by
  have h := enclosure C P Q nB en ht hD hm haR hα hC hnB htail hkin hlow htay f
  calc ‖C f‖ = ‖C (Q f) + (C f - C (Q f))‖ := by rw [add_sub_cancel]
    _ ≤ ‖C (Q f)‖ + ‖C f - C (Q f)‖ := norm_add_le _ _
    _ ≤ φ * nB f + epsilon t D m aR α * nB f := add_le_add (hF f) h
    _ = (φ + epsilon t D m aR α) * nB f := by ring
    _ ≤ 1 * nB f := mul_le_mul_of_nonneg_right hsum (hnB f)
    _ = nB f := one_mul _

end abstract

/-- **The error can be made small.** If `a_R → ∞` (the note: `a(λ) = log|λ| + O(1)`), then for
every `δ > 0` there are `R` and `M` with `ε_{R,M} < δ`. -/
theorem exists_small_enclosure {L t D m : ℝ} {a : ℝ → ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hm : 0 < m) (ha : Tendsto a atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ 0 < a R ∧ ∃ M : ℕ, epsilon t D m (a R) (alphaM L R M) < δ := by
  set c : ℝ := 1 + D / m with hc
  have hc0 : 0 ≤ c := by have : 0 ≤ D / m := div_nonneg hD hm.le; rw [hc]; linarith
  set A0 : ℝ := 4 * t * c / δ ^ 2 + 1 with hA0
  obtain ⟨R, hR0, hRA⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ha.eventually_ge_atTop A0)).exists
  have hA0pos : 0 < A0 := by rw [hA0]; positivity
  have haR : 0 < a R := lt_of_lt_of_le hA0pos hRA
  have h1 : t * c / a R < δ ^ 2 / 4 := by
    rw [div_lt_iff₀ haR]
    have : 4 * t * c / δ ^ 2 < a R := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  have hev : ∀ᶠ M : ℕ in atTop, t * alphaM L R M / m < δ ^ 2 / 4 :=
    Filter.Tendsto.eventually_lt_const (v := (0 : ℝ)) (by positivity)
      (by simpa using ((alphaM_tendsto_zero L R).const_mul t).div_const m)
  obtain ⟨M, hM⟩ := hev.exists
  refine ⟨R, hR0, haR, M, ?_⟩
  have hαnn : 0 ≤ alphaM L R M := alphaM_nonneg hL hR0.le M
  have e1 : Real.sqrt t * Real.sqrt (c / a R) < δ / 2 := by
    rw [← Real.sqrt_mul ht, Real.sqrt_lt' (by positivity)]
    calc t * (c / a R) = t * c / a R := by ring
      _ < δ ^ 2 / 4 := h1
      _ = (δ / 2) ^ 2 := by ring
  have e2 : Real.sqrt t * Real.sqrt (alphaM L R M / m) < δ / 2 := by
    rw [← Real.sqrt_mul ht, Real.sqrt_lt' (by positivity)]
    calc t * (alphaM L R M / m) = t * alphaM L R M / m := by ring
      _ < δ ^ 2 / 4 := hM
      _ = (δ / 2) ^ 2 := by ring
  unfold epsilon
  rw [← hc]
  nlinarith

end GppEnclosure

#print axioms GppEnclosure.alphaM_tendsto_zero
#print axioms GppEnclosure.enclosure
#print axioms GppEnclosure.criterion
#print axioms GppEnclosure.exists_small_enclosure
