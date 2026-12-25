/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.RungOneReduction
import Mathlib.Tactic

/-!
# The `log 5` window: the prime power `4` enters

Daniel's conjecture lane, 2026-12-24: state it exactly,
try it straight in Lean, Lean decides. Locality is
window-by-window coefficient forcing past each `log n`.
Below `log 3` only prime `2` enters
(`GppRungOneReductionTwo`); below `log 4` primes `2, 3`
enter (`GppRungOneReduction`). The next window is
`L < log 5`, where the prime power `4 = 2^2` enters with
`Λ(4) = log 2`, coefficient `log 2 / 2` on the prime side
and `log 2 · cos(r log 4)` in frequency form. Prime `5`
has not entered.

Conjecture tried here, exact: the one-stroke reduction
extends to this window with
`Ψ₅(r) = Re ψ(1/4 + i r/2) - log π - P₅(r)`,
`P₅(r) = A₂ cos(r log 2) + A₃ cos(r log 3) + log 2 cos(r log 4)`,
`β₅(T) = log(T/(2π)) - 1/T - (A₂ + A₃ + log 2)`, and
`weilForm a ≥ poleTerm a + β₅(T) a(0) + (1/2π) ∫_{-T}^{T} |h|² (Ψ₅ - β₅(T))`
for autocorrelation support `L < log 5`, every `T ≥ 2`
(`weilForm_autocorr_ge_five`).

Cheapest falsifier: a shifted coefficient `a ≠ log 2` on
`cos(r log 4)` breaks the frequency identity
`primeSide_autocorr_eq_five` — the coefficient is forced
by `Λ(4) = log 2`, not chosen. `F_θ` control: a shifted
locus `cos(r (log 4 + θ))`, `θ ≠ 0`, is not the prime-side
term; locality forces the exact lag `log 4`. This is the
`e_corr` sewing data one window further: each lag the
window can see carries its exact von Mangoldt coefficient.
`s = Δ` regardless.
-/

namespace GppRungLogFiveReduction

open Complex Set MeasureTheory ArithmeticFunction GppMeyerSpectralWeil
  GppArchimedeanId GppAutocorrTransport GppArithmeticReflection
  GppArchimedeanFrequencySplit GppDigammaVerticalFloor GppWeilLadder
  GppRungOneReduction

/-- `P₅(r) = A₂ cos(r log 2) + A₃ cos(r log 3) + log 2 cos(r log 4)`:
the prime cosine sum below `log 5`, prime power `4` included. -/
noncomputable def primeCosFive (r : ℝ) : ℝ :=
  rungOnePrimeCos r + Real.log 2 * Real.cos (r * Real.log 4)

/-- `A₅ = A₂ + A₃ + log 2`, triangle bound for `P₅`. -/
noncomputable def aFive : ℝ := rungOneA + Real.log 2

/-- `Ψ₅(r) = Re ψ(1/4 + i r/2) - log π - P₅(r)`. -/
noncomputable def symbolFive (r : ℝ) : ℝ :=
  (Complex.digamma ⟨1 / 4, r / 2⟩).re - Real.log Real.pi - primeCosFive r

/-- `β₅(T) = log(T/(2π)) - 1/T - A₅`. -/
noncomputable def betaFive (T : ℝ) : ℝ :=
  Real.log (T / (2 * Real.pi)) - 1 / T - aFive

theorem primeCosFive_le (r : ℝ) : primeCosFive r ≤ aFive := by
  unfold primeCosFive aFive
  have h1 := rungOnePrimeCos_le r
  have hlog : 0 ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : Real.log 2 * Real.cos (r * Real.log 4) ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_left
      (Real.cos_le_one (r * Real.log 4)) hlog
    simpa using this
  linarith

/-- The `n = 2, 3, 4` truncation of the prime side, support
below `log 5`. The `n = 4` coefficient is `Λ(4)/√4 = log 2 / 2`. -/
theorem primeSide_eq_two_three_four {f : ℝ → ℝ} {L : ℝ}
    (hf : HasSupportIn f L) (hL : L < Real.log 5) :
    primeSide f = (Real.log 2 / Real.sqrt 2) *
        (f (Real.log 2) + f (-(Real.log 2)))
      + (Real.log 3 / Real.sqrt 3) *
        (f (Real.log 3) + f (-(Real.log 3)))
      + (Real.log 2 / 2) * (f (Real.log 4) + f (-(Real.log 4))) := by
  have h5 : L < Real.log ((4 : ℕ) + 1) := by norm_num; exact hL
  rw [primeSide_eq_truncation hf h5]
  have hΛ4 : Λ 4 = Real.log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      vonMangoldt_apply_pow (by norm_num),
      vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnot : ¬ IsPrimePow 1 := not_isPrimePow_one
  simp [Finset.sum_range_succ, vonMangoldt_apply_one,
    vonMangoldt_apply_prime Nat.prime_two,
    vonMangoldt_apply_prime Nat.prime_three, hΛ4, hsqrt4]

/-- **The prime side in frequency form** below `log 5`. -/
theorem primeSide_autocorr_eq_five {g : ℝ → ℝ}
    (hg : IsTestFunction g) {L : ℝ}
    (hsupp : HasSupportIn (autocorr g) L) (hL : L < Real.log 5) :
    primeSide (autocorr g) =
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖hline g r‖ ^ 2 * primeCosFive r := by
  rw [primeSide_eq_two_three_four hsupp hL]
  simp only [autocorr_eq_integral_cos hg]
  have hc : ∀ v : ℝ, (fun r : ℝ => ‖hline g r‖ ^ 2 * Real.cos (r * -v)) =
      fun r => ‖hline g r‖ ^ 2 * Real.cos (r * v) := by
    intro v; funext r; rw [mul_neg, Real.cos_neg]
  rw [hc, hc, hc]
  have i2 := integrable_sq_mul_cos hg (Real.log 2)
  have i3 := integrable_sq_mul_cos hg (Real.log 3)
  have i4 := integrable_sq_mul_cos hg (Real.log 4)
  have hsum : ∫ r : ℝ, ‖hline g r‖ ^ 2 * primeCosFive r =
      (2 * Real.log 2 / Real.sqrt 2) *
          (∫ r : ℝ, ‖hline g r‖ ^ 2 * Real.cos (r * Real.log 2))
        + (2 * Real.log 3 / Real.sqrt 3) *
          (∫ r : ℝ, ‖hline g r‖ ^ 2 * Real.cos (r * Real.log 3))
        + Real.log 2 *
          (∫ r : ℝ, ‖hline g r‖ ^ 2 * Real.cos (r * Real.log 4)) := by
    have e : (fun r : ℝ => ‖hline g r‖ ^ 2 * primeCosFive r) =
        (fun r => (2 * Real.log 2 / Real.sqrt 2) *
            (‖hline g r‖ ^ 2 * Real.cos (r * Real.log 2)))
          + (fun r => (2 * Real.log 3 / Real.sqrt 3) *
            (‖hline g r‖ ^ 2 * Real.cos (r * Real.log 3)))
          + (fun r => Real.log 2 *
            (‖hline g r‖ ^ 2 * Real.cos (r * Real.log 4))) := by
      funext r
      simp only [Pi.add_apply]
      unfold primeCosFive rungOnePrimeCos
      ring
    rw [e]
    have step1 := integral_add'
      ((i2.const_mul (2 * Real.log 2 / Real.sqrt 2)).add
        (i3.const_mul (2 * Real.log 3 / Real.sqrt 3)))
      (i4.const_mul (Real.log 2))
    have step2 := integral_add'
      (i2.const_mul (2 * Real.log 2 / Real.sqrt 2))
      (i3.const_mul (2 * Real.log 3 / Real.sqrt 3))
    exact step1.trans (by
      rw [step2, integral_const_mul, integral_const_mul,
        integral_const_mul])
  rw [hsum]
  ring

/-- `|h|² · P₅` is integrable. -/
theorem integrable_sq_mul_primeCosFive {g : ℝ → ℝ}
    (hg : IsTestFunction g) :
    Integrable (fun r : ℝ => ‖hline g r‖ ^ 2 * primeCosFive r) := by
  have i1 := integrable_sq_mul_primeCos hg
  have i4 := (integrable_sq_mul_cos hg (Real.log 4)).const_mul
    (Real.log 2)
  refine (i1.add i4).congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply]; unfold primeCosFive; ring

/-- `Ψ₅(r) - β₅(T) ≥ 0` for `|r| ≥ T ≥ 2`. -/
theorem symbolFive_sub_betaFive_nonneg {T r : ℝ} (hT : 2 ≤ T)
    (hr : T ≤ |r|) : 0 ≤ symbolFive r - betaFive T := by
  have h1 := shifted_symbol_nonneg hT hr
  have h2 := primeCosFive_le r
  have hz : (Complex.digamma (zq r)).re =
      (Complex.digamma ⟨1 / 4, r / 2⟩).re := by
    rw [zq_eq]
  unfold symbolFive betaFive
  unfold cT at h1
  rw [hz] at h1
  linarith [h1, h2]

/-- **The `log 5` one-stroke reduction.** Autocorrelation
support `L < log 5`, every `T ≥ 2`:
`poleTerm a + β₅(T) a(0) + (1/2π) ∫_{-T}^{T} |h|² (Ψ₅ - β₅(T)) ≤ weilForm a`. -/
theorem weilForm_autocorr_ge_five {g : ℝ → ℝ}
    (hg : IsTestFunction g) {L : ℝ}
    (hsupp : HasSupportIn (autocorr g) L) (hL : L < Real.log 5)
    {T : ℝ} (hT : 2 ≤ T) :
    poleTerm (autocorr g) + betaFive T * autocorr g 0 +
        (1 / (2 * Real.pi)) * ∫ r in Ioo (-T) T,
          ‖hline g r‖ ^ 2 * (symbolFive r - betaFive T)
      ≤ weilForm (autocorr g) := by
  set F : ℝ → ℝ := fun r => ‖hline g r‖ ^ 2 * (symbolFive r - betaFive T)
    with hF
  have hsym : ∀ r, symbolFive r =
      ((Complex.digamma (zq r)).re - Real.log Real.pi) - primeCosFive r := by
    intro r; unfold symbolFive; rw [zq_eq]
  have hA : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2 *
      ((Complex.digamma (zq r)).re - Real.log Real.pi)) := by
    refine ((integrable_sq_mul_re hg).sub
      ((integrable_sq hg).mul_const (Real.log Real.pi))).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]; ring
  have hFint : Integrable F := by
    refine ((hA.sub (integrable_sq_mul_primeCosFive hg)).sub
      ((integrable_sq hg).mul_const (betaFive T))).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [hF, Pi.sub_apply, hsym]; ring
  have hfull : ∫ r : ℝ, F r =
      2 * Real.pi * (weilForm (autocorr g) - poleTerm (autocorr g))
        - betaFive T * (2 * Real.pi * autocorr g 0) := by
    have heq := archimedeanTerm_autocorr_eq hg
    have hp := primeSide_autocorr_eq_five hg hsupp hL
    have hs : ∫ r : ℝ, F r =
        (∫ r : ℝ, ‖hline g r‖ ^ 2 *
          ((Complex.digamma (zq r)).re - Real.log Real.pi))
          - (∫ r : ℝ, ‖hline g r‖ ^ 2 * primeCosFive r)
          - betaFive T * ∫ r : ℝ, ‖hline g r‖ ^ 2 := by
      have hAP : Integrable (fun r : ℝ => ‖hline g r‖ ^ 2 *
          ((Complex.digamma (zq r)).re - Real.log Real.pi)
          - ‖hline g r‖ ^ 2 * primeCosFive r) :=
        hA.sub (integrable_sq_mul_primeCosFive hg)
      have hB : Integrable (fun r : ℝ => betaFive T * ‖hline g r‖ ^ 2) :=
        (integrable_sq hg).const_mul _
      have e1 : ∫ r : ℝ, F r = ∫ r : ℝ, ((‖hline g r‖ ^ 2 *
          ((Complex.digamma (zq r)).re - Real.log Real.pi)
          - ‖hline g r‖ ^ 2 * primeCosFive r)
          - betaFive T * ‖hline g r‖ ^ 2) := by
        congr 1; funext r; simp only [hF, hsym]; ring
      rw [e1, integral_sub hAP hB,
        integral_sub hA (integrable_sq_mul_primeCosFive hg),
        integral_const_mul]
    rw [hs, integral_sq hg]
    unfold weilForm
    rw [heq, hp]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hcompl : ∀ r ∈ (Ioo (-T) T)ᶜ, 0 ≤ F r := by
    intro r hr
    have hr' : T ≤ |r| := by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hr
      rcases hr with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h
    exact mul_nonneg (sq_nonneg _)
      (symbolFive_sub_betaFive_nonneg hT hr')
  have hdrop : ∫ r in Ioo (-T) T, F r ≤ ∫ r : ℝ, F r := by
    have hsplit := integral_add_compl
      (measurableSet_Ioo (a := -T) (b := T)) hFint
    have hnn : 0 ≤ ∫ r in (Ioo (-T) T)ᶜ, F r :=
      setIntegral_nonneg measurableSet_Ioo.compl hcompl
    linarith
  rw [hfull] at hdrop
  have h2pi : 0 < 1 / (2 * Real.pi) := by positivity
  have hle := mul_le_mul_of_nonneg_left hdrop h2pi.le
  have e : 1 / (2 * Real.pi) *
      (2 * Real.pi * (weilForm (autocorr g) - poleTerm (autocorr g))
        - betaFive T * (2 * Real.pi * autocorr g 0)) =
      weilForm (autocorr g) - poleTerm (autocorr g)
        - betaFive T * autocorr g 0 := by
    field_simp
  rw [e] at hle
  show poleTerm (autocorr g) + betaFive T * autocorr g 0 +
    1 / (2 * Real.pi) * ∫ r in Ioo (-T) T, F r ≤ _
  linarith

end GppRungLogFiveReduction

#print axioms GppRungLogFiveReduction.primeSide_eq_two_three_four
#print axioms GppRungLogFiveReduction.primeSide_autocorr_eq_five
#print axioms GppRungLogFiveReduction.weilForm_autocorr_ge_five
