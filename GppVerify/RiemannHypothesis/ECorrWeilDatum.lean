/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrFourFaceFinite
import GppVerify.RiemannHypothesis.ArithmeticReflectionPositivity

/-!
# The concrete four-face datum of the Weil form

`GppECorrFourFaceFinite.eCorrValue F = F.diagonal + F.archimedean - F.prime` is stated over free
real fields.  Here the three faces are instantiated by the tree's concrete terms of a test
autocorrelation `g`:

* `diagonal   := poleTerm g`            (`∫ g(u)·2cosh(u/2) du`),
* `archimedean := archimedeanTerm g`    (the gamma-factor term `A∞`),
* `prime      := primeSide g`           (`Σ_n Λ(n)/√n · (g(log n) + g(−log n))`).

With this datum `eCorrValue (weilFace g) = weilForm g` exactly, with the same sign: the sign
pattern `+ + −` of the four-face form is the sign pattern of `weilForm = pole + A∞ − primeSide`.

* `weilFace`: the datum.
* `eCorrValue_weilFace`: `eCorrValue (weilFace g) = weilForm g` (definitional).
* `arp_iff_eCorr_nonneg`: `ArithmeticReflectionPositivity` is exactly nonnegativity of
  `eCorrValue (weilFace (autocorr f))` over smooth compactly supported `f`.
* `weilFace_prime_eq_zero`: below the first prime, `L < log 2`, the prime face vanishes.
* `eCorrValue_weilFace_rung_zero`: there the value is the diagonal plus archimedean faces.

Scope: this ties the abstract face pattern to the concrete Weil terms by definition.  It adds no
positivity; `ArithmeticReflectionPositivity` remains the named premise it is elsewhere.
-/

noncomputable section

namespace GppECorrWeilDatum

open GppECorrFourFaceFinite GppArithmeticReflection GppArchimedeanFloor GppWeilLadder
open scoped ContDiff

/-- The concrete four-face datum of a test autocorrelation `g`: pole, gamma factor, prime side. -/
def weilFace (g : ℝ → ℝ) : FourFace where
  diagonal := poleTerm g
  archimedean := archimedeanTerm g
  prime := primeSide g

/-- **The four-face value of the Weil datum is the Weil form**, same sign. -/
theorem eCorrValue_weilFace (g : ℝ → ℝ) : eCorrValue (weilFace g) = weilForm g := rfl

/-- `ArithmeticReflectionPositivity` is nonnegativity of the four-face value of the Weil datum on
the autocorrelations of smooth compactly supported functions. -/
theorem arp_iff_eCorr_nonneg :
    ArithmeticReflectionPositivity ↔
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        0 ≤ eCorrValue (weilFace (autocorr f)) := by
  unfold ArithmeticReflectionPositivity
  simp only [eCorrValue_weilFace]

/-- Below the first prime the prime face of the Weil datum is zero. -/
theorem weilFace_prime_eq_zero {f : ℝ → ℝ} {L : ℝ} (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0)
    (hL : L < Real.log 2) : (weilFace (autocorr f)).prime = 0 :=
  primeSide_eq_zero_of_support_lt_log_two (autocorr_hasSupportIn hsupp) hL

/-- On rung zero the four-face value is the diagonal plus archimedean faces. -/
theorem eCorrValue_weilFace_rung_zero {f : ℝ → ℝ} {L : ℝ}
    (hsupp : ∀ y : ℝ, L / 2 < |y| → f y = 0) (hL : L < Real.log 2) :
    eCorrValue (weilFace (autocorr f)) =
      (weilFace (autocorr f)).diagonal + (weilFace (autocorr f)).archimedean := by
  unfold eCorrValue
  rw [weilFace_prime_eq_zero hsupp hL, sub_zero]

end GppECorrWeilDatum

end

#print axioms GppECorrWeilDatum.eCorrValue_weilFace
#print axioms GppECorrWeilDatum.arp_iff_eCorr_nonneg
#print axioms GppECorrWeilDatum.weilFace_prime_eq_zero
#print axioms GppECorrWeilDatum.eCorrValue_weilFace_rung_zero
