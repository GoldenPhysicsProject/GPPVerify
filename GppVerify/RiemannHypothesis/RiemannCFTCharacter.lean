/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.RiemannCFTHoleCount
import GppVerify.RiemannHypothesis.ExplicitFormulaAssembly

/-!
# Theorem 7, item 1B: the count is Weil's explicit formula

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5), §4.
Statement source: blueprint Theorem 1B (`hole_character`), L1B.1–L1B.4,
and the `MeyerTraceEven` instance — here the instance `meyerTrace` of the
§4.3-repaired `MeyerSpectralWeil` structure, whose trace fields are now
stated on even test functions. The structure is thereby inhabited with the
true multiplicities: poles `0, 1` in `π₊`, nontrivial zeros with
`zeroMult` in `π₋`.
-/

open Complex Set MeasureTheory

namespace GppRiemannCFTThm7

open GppMeyerSpectralWeil GppWeilCriterion GppXiZeroCounting
  GppArithmeticReflection GppWeilLadder GppArchimedeanFloor

/-- L1B.1. A test function times an exponential is integrable. -/
theorem integrable_test_mul_exp {g : ℝ → ℝ} (hg : IsTestFunction g) (c : ℂ) :
    Integrable (fun u : ℝ => (g u : ℂ) * Complex.exp (c * u)) :=
  ((Complex.continuous_ofReal.comp hg.1.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
    ((hg.2.comp_left Complex.ofReal_zero).mul_right)

/-- L1B.2. The pole part of the spectral transform is `poleTerm`. -/
theorem pole_eq {g : ℝ → ℝ} (hg : IsTestFunction g) :
    spectralTransform g 0 + spectralTransform g 1 = (poleTerm g : ℂ) :=
  poleSpectral_eq_poleTerm g (integrable_test_mul_exp hg _) (integrable_test_mul_exp hg _)

/-- **Theorem 1B** (`hole_character`). For an even test function, the
multiplicity-weighted hole sum converges, and pole trace minus hole trace
equals primes minus the archimedean place. -/
theorem hole_character {g : ℝ → ℝ} (hg : IsEvenTest g) :
    Summable (fun ρ : nontrivialZeros => (zeroMult ρ : ℂ) * spectralTransform g ρ) ∧
      (spectralTransform g 0 + spectralTransform g 1) -
          ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
        (primeSide g : ℂ) - (archimedeanTerm g : ℂ) := by
  obtain ⟨hsum, hform⟩ := GppExplicitFormulaAssembly.explicit_formula_even hg.1 hg.2
  refine ⟨hsum, ?_⟩
  rw [pole_eq hg.1, hform]
  unfold weilForm
  push_cast
  ring

/-- L1B.4. Nontrivial zeros have positive multiplicity. -/
theorem zeroMult_pos {ρ : ℂ} (hρ : ρ ∈ nontrivialZeros) : 0 < zeroMult ρ :=
  GppXiZeroCounting.one_le_zeroMult hρ

open Classical in
/-- The `π₋` multiplicity: `zeroMult` on nontrivial zeros, `0` elsewhere. -/
noncomputable def multMinus (ρ : ℂ) : ℕ :=
  if ρ ∈ nontrivialZeros then zeroMult ρ else 0

/-- L1B.3. The subtype zero sum is the sum over all of `ℂ` with `multMinus`. -/
theorem tsum_subtype_eq (g : ℝ → ℝ) :
    ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ =
      ∑' ρ : ℂ, (multMinus ρ : ℂ) * spectralTransform g ρ := by
  calc ∑' ρ : nontrivialZeros, (zeroMult ρ : ℂ) * spectralTransform g ρ
      = ∑' ρ : nontrivialZeros, (multMinus ρ : ℂ) * spectralTransform g ρ :=
        tsum_congr fun ρ => by simp [multMinus, ρ.2]
    _ = ∑' ρ : ℂ, nontrivialZeros.indicator
          (fun ρ => (multMinus ρ : ℂ) * spectralTransform g ρ) ρ :=
        tsum_subtype nontrivialZeros (fun ρ => (multMinus ρ : ℂ) * spectralTransform g ρ)
    _ = ∑' ρ : ℂ, (multMinus ρ : ℂ) * spectralTransform g ρ :=
        tsum_congr fun ρ => by
          by_cases hρ : ρ ∈ nontrivialZeros <;> simp [Set.indicator, hρ, multMinus]

/-- The Meyer structure, inhabited with the true multiplicities on the
even test class (blueprint §4.3 fix + L1B instance). -/
noncomputable def meyerTrace : MeyerSpectralWeil where
  multPlus s := if s = 0 ∨ s = 1 then 1 else 0
  multMinus := multMinus
  tracePlus g := spectralTransform g 0 + spectralTransform g 1
  traceMinus g := ∑' ρ : ℂ, (multMinus ρ : ℂ) * spectralTransform g ρ
  plus_poles s := by
    by_cases hs : s = 0 ∨ s = 1 <;> simp [hs]
  minus_zeros s := by
    by_cases hs : s ∈ nontrivialZeros
    · unfold multMinus; rw [if_pos hs]
      exact ⟨fun _ => hs, fun _ => Nat.pos_iff_ne_zero.mp (zeroMult_pos hs)⟩
    · unfold multMinus; rw [if_neg hs]
      exact ⟨fun h => absurd hs (by simpa using h), fun h => absurd h hs⟩
  tracePlus_spectral _ _ := rfl
  traceMinus_spectral _ _ := rfl
  character_identity g hg := by
    have h := (hole_character hg).2
    rwa [tsum_subtype_eq g] at h

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.hole_character
#print axioms GppRiemannCFTThm7.meyerTrace
