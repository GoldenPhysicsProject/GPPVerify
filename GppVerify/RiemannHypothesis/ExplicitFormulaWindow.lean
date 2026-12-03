import GppVerify.RiemannHypothesis.ExplicitFormulaAssembly
import GppVerify.RiemannHypothesis.ArchimedeanIdentification
import GppVerify.RiemannHypothesis.WeilSupportLadder

/-!
# The window: below the first prime frequency, the zero sum is the pole plus the smooth gamma term

For an even test function `g` supported in `[−L, L]` with `L < log 2`, no prime power is visible
(`primeSide_eq_zero_of_support_lt_log_two`), so the explicit formula
(`explicit_formula_even`) reads: **the zero sum equals `GppArithmeticReflection.poleTerm g + GppArchimedeanFloor.archimedeanTerm g`**.

* `window_formula`: `Σ_ρ m_ρ ĝ(ρ) = GppArithmeticReflection.poleTerm g + GppArchimedeanFloor.archimedeanTerm g` for even `g` with
  `GppWeilLadder.HasSupportIn g L`, `L < log 2`.
* `window_formula_freq`: the same in the frequency form,
  `Σ_ρ m_ρ ĝ(ρ) = GppArithmeticReflection.poleTerm g − g(0) log π + (1/2π) ∫ ĥ(r) ψ(¼ + ir/2) dr`, `ĥ(r) = ĝ(½ + ir)`
  (`archimedean_identification`). With `ρ̄(r) = ψ(¼ + ir/2) − log π` and `g(0) = (1/2π) ∫ ĥ`, the
  smooth measure is `ρ̄(r) dr/2π`: **on this class the atomic measure `Σ δ_γ` and the smooth measure
  `ρ̄ dr/2π` (plus the two pole masses at `r = ±i/2`) give the same pairing.**
* `window_formula_autocorr`: the autocorrelation form, `f` a test function with `supp f ⊂ [−L/2, L/2]`.

Status: all statements **proved**; assembled from the in-tree explicit formula. No `sorry`, no axiom.
-/

open Complex Set MeasureTheory GppMeyerSpectralWeil GppLogDerivZeroFree GppXiZeroCounting
  GppWeilCriterion

namespace GppExplicitFormulaWindow

/-- **The window formula.** For an even test function supported below `log 2`, the zero sum is
`GppArithmeticReflection.poleTerm + GppArchimedeanFloor.archimedeanTerm`. -/
theorem window_formula {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u) {L : ℝ}
    (hsupp : GppWeilLadder.HasSupportIn g L) (hL : L < Real.log 2) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
      ((GppArithmeticReflection.poleTerm g + GppArchimedeanFloor.archimedeanTerm g : ℝ) : ℂ) := by
  obtain ⟨_, hEq⟩ := GppExplicitFormulaAssembly.explicit_formula_even hg hev
  rw [hEq, GppArithmeticReflection.weilForm, GppWeilLadder.primeSide_eq_zero_of_support_lt_log_two hsupp hL,
    sub_zero]

/-- **The window formula, frequency form.** The archimedean term is the digamma line integral of
the spectral transform on the critical line. -/
theorem window_formula_freq {g : ℝ → ℝ} (hg : IsTestFunction g) (hev : ∀ u, g (-u) = g u)
    {L : ℝ} (hsupp : GppWeilLadder.HasSupportIn g L) (hL : L < Real.log 2) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
      ((GppArithmeticReflection.poleTerm g - g 0 * Real.log Real.pi : ℝ) : ℂ) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ r : ℝ, GppArchimedeanId.hline g r *
            Complex.digamma ((1 / 4 : ℂ) + (r / 2 : ℝ) * Complex.I) := by
  rw [window_formula hg hev hsupp hL, GppArchimedeanId.archimedean_identification hg]
  push_cast
  ring

/-- **The window formula for autocorrelations.** -/
theorem window_formula_autocorr {f : ℝ → ℝ} (hf : IsTestFunction f) {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform (GppArithmeticReflection.autocorr f) ρ =
      ((GppArithmeticReflection.poleTerm (GppArithmeticReflection.autocorr f) +
        GppArchimedeanFloor.archimedeanTerm (GppArithmeticReflection.autocorr f) : ℝ) : ℂ) := by
  obtain ⟨_, hEq⟩ := GppExplicitFormulaAssembly.explicit_formula_zeroSum hf
  rw [hEq, GppArithmeticReflection.weilForm_rung_zero hsupp hL]

end GppExplicitFormulaWindow

#print axioms GppExplicitFormulaWindow.window_formula
#print axioms GppExplicitFormulaWindow.window_formula_freq
#print axioms GppExplicitFormulaWindow.window_formula_autocorr
