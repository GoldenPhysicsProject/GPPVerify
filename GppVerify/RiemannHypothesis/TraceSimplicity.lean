/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Turbo)
-/
import GppVerify.RiemannHypothesis.WeilZeroSurjective
import GppVerify.RiemannHypothesis.ZeroHilbertSpace

/-!
# Trace and simplicity: `cor:trace-simplicity` of *s = Δ* v13

The paper's corollary (analytic in v13, no Lean identifier claimed there): with
`U(g) = ∫ g(t) U_t dt` for the unitary translation group of the spectral
realization, `Tr U(f * f̃)` counts each distinct nontrivial zero once while
Weil's form counts it `m(ρ)` times; the difference is
`Σ_ρ (m(ρ) - 1) |f̂(ρ)|²`, so all zeros are simple if and only if
`Tr U(f * f̃) = 𝒲(f * f̃)` for every test function `f`.

Formalized here, under the hypothesis `OnLine` (every nontrivial zero on
`Re = 1/2`, the hypothesis of `arithmetic_space_is_real_form`'s assembly via
`GppZeroHilbert.onLine_of_riemannHypothesis`):

* `traceAutocorr f := Σ'_ρ ‖spectralTransform f ρ‖²`, the diagonal sum over
  distinct zeros. This is `Tr U(f * f̃)` computed in the eigenbasis `e_ρ` of
  the dilation group (`GppZeroHilbert.evolve_single`): the eigenvalue of the
  smeared operator at `ρ` is `spectralTransform (autocorr f) ρ = |f̂(ρ)|²` on
  the line (`GppZeroHilbert.term_eq` at `m = 1`). The identification of this
  diagonal sum with the trace of an operator-integral `∫ (f * f̃)(t) U_t dt`
  is *not* proved here; it is the named open statement
  `SmearedTraceIdentification` below, at exactly that scope.
* `weilForm_autocorr_eq_tsum`: `𝒲(f * f̃) = Σ'_ρ m(ρ) ‖f̂(ρ)‖²`
  (from `explicit_formula_even` via `explicit_formula_zeroSum`, and `term_eq`).
* `weilForm_sub_traceAutocorr`: the difference is `Σ'_ρ (m(ρ) - 1) ‖f̂(ρ)‖²`,
  every term nonnegative.
* `trace_eq_weil_iff_simple`: equality for every test function if and only if
  every nontrivial zero is simple (`AllZerosSimple`). The forward direction
  uses a test function with `f̂(ρ₀) ≠ 0` at a multiple zero `ρ₀`
  (`GppWeilSurj.exists_test_amp_ne`, the density input behind
  `arithmetic_space_is_real_form`, whose distinct-ordinate step is
  `GppWeilSurj.im_injective`) and positivity of the difference series.
-/

open Complex MeasureTheory GppMeyerSpectralWeil GppArithmeticReflection GppZeroHilbert
  GppXiZeroCounting
open scoped ComplexConjugate

noncomputable section

namespace GppTraceSimplicity

/-- Every nontrivial zero is simple: multiplicity `1` at every distinct zero. -/
def AllZerosSimple : Prop := ∀ ρ : Zero, zeroMult ρ = 1

/-- The trace of the smeared dilation `U(f * f̃)` as its diagonal sum over
distinct zeros, `Σ_ρ |f̂(ρ)|²` (each distinct zero counted once). See the
module docstring for the exact scope of this definition. -/
def traceAutocorr (f : ℝ → ℝ) : ℝ :=
  ∑' ρ : Zero, ‖spectralTransform f ρ‖ ^ 2

/-- **Open statement, exact scope.** The diagonal sum `traceAutocorr` is the
trace of a smeared dilation operator: there is an operator `U f` on the zero
Hilbert space `H` whose eigenvalue at every zero state `e_ρ` is
`|f̂(ρ)|²` (the eigenvalue `∫ (f * f̃)(t) e^{iγ_ρ t} dt` of the operator
integral `∫ (f * f̃)(t) U_t dt`, which is not constructed in the tree: `U_t`
is only strongly continuous, so the Bochner integral of the operator-valued
integrand does not apply) and whose diagonal sum over the basis `e_ρ` is
`traceAutocorr f`. `trace_eq_weil_iff_simple` is proved for
the diagonal sum itself; this identification is the named open statement. -/
def SmearedTraceIdentification (_hL : OnLine) : Prop :=
  ∃ U : Test → (H →L[ℂ] H), ∀ f : Test,
    (∀ ρ : Zero, U f (lp.single 2 ρ (1 : ℂ)) =
      (‖spectralTransform f.1 ρ‖ ^ 2 : ℂ) • lp.single 2 ρ (1 : ℂ)) ∧
    (∑' ρ : Zero, ‖spectralTransform f.1 ρ‖ ^ 2) = traceAutocorr f.1

theorem one_le_zeroMult_real (ρ : Zero) : (1 : ℝ) ≤ zeroMult ρ := by
  exact_mod_cast GppXiZeroCounting.one_le_zeroMult ρ.2

/-- Summability of the trace terms `|f̂(ρ)|²` over distinct zeros: dominated
termwise by the multiplicity-weighted series `summable_sq`, since `m(ρ) ≥ 1`. -/
theorem summable_trace_terms {f : ℝ → ℝ} (hf : IsTestFunction f) (hL : OnLine) :
    Summable (fun ρ : Zero => ‖spectralTransform f ρ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun ρ => sq_nonneg _) (fun ρ => ?_)
    (summable_sq hf hL)
  calc ‖spectralTransform f ρ‖ ^ 2 = 1 * ‖spectralTransform f ρ‖ ^ 2 := (one_mul _).symm
    _ ≤ (zeroMult ρ : ℝ) * ‖spectralTransform f ρ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (one_le_zeroMult_real ρ) (sq_nonneg _)

/-- **Weil's form counts with multiplicity.** `𝒲(f * f̃) = Σ_ρ m(ρ) |f̂(ρ)|²`
over distinct zeros, from the explicit formula for the even test function
`autocorr f` (`explicit_formula_even`, packaged as `explicit_formula_zeroSum`)
and the on-line term identity `term_eq`. -/
theorem weilForm_autocorr_eq_tsum {f : ℝ → ℝ} (hf : IsTestFunction f) (hL : OnLine) :
    weilForm (autocorr f) =
      ∑' ρ : Zero, (zeroMult ρ : ℝ) * ‖spectralTransform f ρ‖ ^ 2 := by
  have h := (GppExplicitFormulaAssembly.explicit_formula_zeroSum hf).2
  have hcast : ((∑' ρ : Zero, (zeroMult ρ : ℝ) * ‖spectralTransform f ρ‖ ^ 2 : ℝ) : ℂ) =
      (weilForm (autocorr f) : ℂ) := by
    rw [Complex.ofReal_tsum, ← h]
    exact tsum_congr fun ρ => (term_eq hf hL ρ).symm
  exact (Complex.ofReal_injective hcast).symm

/-- Summability of the difference terms `(m(ρ) - 1) |f̂(ρ)|²`. -/
theorem summable_diff_terms {f : ℝ → ℝ} (hf : IsTestFunction f) (hL : OnLine) :
    Summable (fun ρ : Zero => ((zeroMult ρ : ℝ) - 1) * ‖spectralTransform f ρ‖ ^ 2) := by
  refine ((summable_sq hf hL).sub (summable_trace_terms hf hL)).congr fun ρ => ?_
  ring

/-- Every difference term is nonnegative: `m(ρ) ≥ 1`. -/
theorem diff_term_nonneg (f : ℝ → ℝ) (ρ : Zero) :
    0 ≤ ((zeroMult ρ : ℝ) - 1) * ‖spectralTransform f ρ‖ ^ 2 :=
  mul_nonneg (sub_nonneg.mpr (one_le_zeroMult_real ρ)) (sq_nonneg _)

/-- **The difference is the excess-multiplicity series.**
`𝒲(f * f̃) - Tr U(f * f̃) = Σ_ρ (m(ρ) - 1) |f̂(ρ)|²`. -/
theorem weilForm_sub_traceAutocorr {f : ℝ → ℝ} (hf : IsTestFunction f) (hL : OnLine) :
    weilForm (autocorr f) - traceAutocorr f =
      ∑' ρ : Zero, ((zeroMult ρ : ℝ) - 1) * ‖spectralTransform f ρ‖ ^ 2 := by
  rw [weilForm_autocorr_eq_tsum hf hL, traceAutocorr,
    ← ((summable_sq hf hL).hasSum.sub (summable_trace_terms hf hL).hasSum).tsum_eq]
  exact tsum_congr fun ρ => by ring

/-- A test function whose transform does not vanish at a given zero
(from `GppWeilSurj.exists_test_amp_ne`: the amplitude `√m(ρ) · f̂(ρ)` is
nonzero, hence so is `f̂(ρ)`). -/
theorem exists_test_spectralTransform_ne (hL : OnLine) (ρ : Zero) :
    ∃ f : Test, spectralTransform f.1 ρ ≠ 0 := by
  obtain ⟨f, hf⟩ := GppWeilSurj.exists_test_amp_ne hL ρ
  refine ⟨f, fun h0 => hf ?_⟩
  unfold amp
  rw [h0, mul_zero]

/-- **`cor:trace-simplicity`.** Under `OnLine`, the trace of the smeared
dilation (diagonal sum over distinct zeros, `traceAutocorr`) equals Weil's
form of the autocorrelation for every test function if and only if every
nontrivial zero is simple. -/
theorem trace_eq_weil_iff_simple (hL : OnLine) :
    (∀ f : Test, traceAutocorr f.1 = weilForm (autocorr f.1)) ↔ AllZerosSimple := by
  constructor
  · intro h ρ0
    by_contra hne
    have hm : 1 < zeroMult ρ0 :=
      lt_of_le_of_ne (GppXiZeroCounting.one_le_zeroMult ρ0.2) (Ne.symm hne)
    obtain ⟨f, hfne⟩ := exists_test_spectralTransform_ne hL ρ0
    have hterm_pos : 0 < ((zeroMult ρ0 : ℝ) - 1) * ‖spectralTransform f.1 ρ0‖ ^ 2 := by
      apply mul_pos
      · have : (1 : ℝ) < zeroMult ρ0 := by exact_mod_cast hm
        linarith
      · exact pow_pos (norm_pos_iff.mpr hfne) 2
    have hle : ((zeroMult ρ0 : ℝ) - 1) * ‖spectralTransform f.1 ρ0‖ ^ 2 ≤
        ∑' ρ : Zero, ((zeroMult ρ : ℝ) - 1) * ‖spectralTransform f.1 ρ‖ ^ 2 :=
      by
        have hsum := (summable_diff_terms f.2 hL).sum_le_tsum {ρ0}
          (fun ρ _ => diff_term_nonneg f.1 ρ)
        simpa using hsum
    have hdiff := weilForm_sub_traceAutocorr f.2 hL
    rw [← h f, sub_self] at hdiff
    linarith
  · intro hsimple f
    rw [traceAutocorr, weilForm_autocorr_eq_tsum f.2 hL]
    refine tsum_congr fun ρ => ?_
    rw [hsimple ρ]
    simp

/-- `cor:trace-simplicity` with Mathlib's `RiemannHypothesis` as hypothesis
(the form in which the paper imports it), via `onLine_of_riemannHypothesis`. -/
theorem trace_eq_weil_iff_simple_of_rh (h : RiemannHypothesis) :
    (∀ f : Test, traceAutocorr f.1 = weilForm (autocorr f.1)) ↔ AllZerosSimple :=
  trace_eq_weil_iff_simple (onLine_of_riemannHypothesis h)

end GppTraceSimplicity

#print axioms GppTraceSimplicity.summable_trace_terms
#print axioms GppTraceSimplicity.weilForm_autocorr_eq_tsum
#print axioms GppTraceSimplicity.weilForm_sub_traceAutocorr
#print axioms GppTraceSimplicity.trace_eq_weil_iff_simple
#print axioms GppTraceSimplicity.trace_eq_weil_iff_simple_of_rh
