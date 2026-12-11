/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.RiemannCFTUnitaryCount
import GppVerify.RiemannHypothesis.AlpogeGRHImport
import GppVerify.RiemannHypothesis.RiemannCFTLogMoment

/-!
# Theorem 7 ("The hole count"), assembled

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5), §9 item 5.
Statement source: blueprint assembly `riemannCFT_thm7 (hRH) :
<1A> ∧ <1B> ∧ <2A> ∧ <2B> ∧ <2C> ∧ <3D>`, with each item stated in full
below. Items 1A, 1B, 2A, 2B are unconditional; 2C and 3D are conditional
on `hRH : RiemannHypothesis` (discharged in-tree by Alpöge's imported
`riemannHypothesis`, see `riemannCFT_thm7_unconditional`).
-/

open Complex Set Filter ArithmeticFunction

namespace GppRiemannCFTThm7

open GppMeyerSpectralWeil GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppWeilLadder GppArchimedeanFloor

/-- **Theorem 7** (`riemannCFT_thm7`). The hole count: holes are the zeros
with multiplicity (1A), their character is Weil's explicit formula (1B),
Weil positivity is the line (2A), semi-local equals global on small
support (2B), positivity holds given `hRH` (2C), and holes are unitary
states, counted, countably many (3D). -/
theorem riemannCFT_thm7 (hRH : RiemannHypothesis) :
    (∀ ρ ∈ strip, ∀ m : ℕ, HoleOrderGE ρ m ↔ m ≤ zeroMult ρ) ∧
    (∀ g : ℝ → ℝ, IsEvenTest g →
      Summable (fun ρ : nontrivialZeros => (zeroMult ρ : ℂ) * spectralTransform g ρ) ∧
        (spectralTransform g 0 + spectralTransform g 1) -
            ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
          (primeSide g : ℂ) - (archimedeanTerm g : ℂ)) ∧
    (ArithmeticReflectionPositivity ↔ ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2) ∧
    (∀ {f : ℝ → ℝ}, IsTestFunction f → ∀ {L : ℝ},
      (∀ y : ℝ, L / 2 < |y| → f y = 0) → ∀ {N : ℕ}, L < Real.log (N + 1) →
      weilForm (autocorr f) = poleTerm (autocorr f) + archimedeanTerm (autocorr f) -
        ∑ n ∈ Finset.range (N + 1),
          (Λ n / Real.sqrt n) * (autocorr f (Real.log n) + autocorr f (-(Real.log n)))) ∧
    ArithmeticReflectionPositivity ∧
    ((∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 ∧ GppUnitaryWeights.IsWeight ρ ∧
      (∃ M, ∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R ≤ M) ∧
      (∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R = 1) ∧
      ¬ GppUnitaryHologram.IsNormalizable ρ) ∧
    (∀ ρ ∈ strip, 0 < zeroMult ρ → ρ ∈ nontrivialZeros ∧ HoleOrderGE ρ (zeroMult ρ)) ∧
    nontrivialZeros.Countable) :=
  ⟨fun _ρ hρ m => holeOrder_iff hρ m,
   fun _ hg => hole_character hg,
   weil_count_iff_line,
   semilocal_count,
   weil_positive hRH,
   hole_count_unitary hRH⟩

/-- Theorem 7 unconditional, with `hRH` discharged by Alpöge's imported
proof. The statement is `riemannCFT_thm7`'s, at `hRH := riemannHypothesis`. -/
theorem riemannCFT_thm7_unconditional :
    (∀ ρ ∈ strip, ∀ m : ℕ, HoleOrderGE ρ m ↔ m ≤ zeroMult ρ) ∧
    (∀ g : ℝ → ℝ, IsEvenTest g →
      Summable (fun ρ : nontrivialZeros => (zeroMult ρ : ℂ) * spectralTransform g ρ) ∧
        (spectralTransform g 0 + spectralTransform g 1) -
            ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
          (primeSide g : ℂ) - (archimedeanTerm g : ℂ)) ∧
    (ArithmeticReflectionPositivity ↔ ∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2) ∧
    (∀ {f : ℝ → ℝ}, IsTestFunction f → ∀ {L : ℝ},
      (∀ y : ℝ, L / 2 < |y| → f y = 0) → ∀ {N : ℕ}, L < Real.log (N + 1) →
      weilForm (autocorr f) = poleTerm (autocorr f) + archimedeanTerm (autocorr f) -
        ∑ n ∈ Finset.range (N + 1),
          (Λ n / Real.sqrt n) * (autocorr f (Real.log n) + autocorr f (-(Real.log n)))) ∧
    ArithmeticReflectionPositivity ∧
    ((∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 ∧ GppUnitaryWeights.IsWeight ρ ∧
      (∃ M, ∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R ≤ M) ∧
      (∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R = 1) ∧
      ¬ GppUnitaryHologram.IsNormalizable ρ) ∧
    (∀ ρ ∈ strip, 0 < zeroMult ρ → ρ ∈ nontrivialZeros ∧ HoleOrderGE ρ (zeroMult ρ)) ∧
    nontrivialZeros.Countable) :=
  riemannCFT_thm7 GppAlpogeImport.riemannHypothesis_alpoge

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.riemannCFT_thm7
#print axioms GppRiemannCFTThm7.riemannCFT_thm7_unconditional
