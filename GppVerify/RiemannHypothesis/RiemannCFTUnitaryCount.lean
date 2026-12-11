/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Flint)
-/
import GppVerify.RiemannHypothesis.RiemannCFTWeilCount
import GppVerify.RiemannHypothesis.UnitaryDilationWeights
import GppVerify.RiemannHypothesis.UnitaryHologramAssembly
import GppVerify.RiemannHypothesis.CesaroPrincipalSeriesSelector
import GppVerify.RiemannHypothesis.ConditionalWeightStateLine
import GppVerify.RiemannHypothesis.XiLogDerivative
import GppVerify.RiemannHypothesis.XiReflection

/-!
# Theorem 7, item 3: holes are states of the unitary theory

Blueprint: `THM7_BLUEPRINT.md` @ `a3ced01` (GPPDiscovery5), §6.
Statement source: blueprint 3A (`hole_is_state`), 3A'
(`isWeightState_of_re`), 3B (`counted_is_hole`), 3C (`holes_countable`,
`continuum_of_weights`), 3D (`hole_count_unitary`).
-/

open Complex Set Filter

namespace GppRiemannCFTThm7

open GppWeilCriterion GppXiZeroCounting

/-- 3A (`hole_is_state`). Given `hRH`, every hole is a scattering-normalized
state of dimension `Δ = ρ`: on the line, a unitary weight, Cesàro norm
exactly `1`, and not an `L²(0,1]` bound state. -/
theorem hole_is_state (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : ρ ∈ nontrivialZeros) :
    ρ.re = 1 / 2 ∧ GppUnitaryWeights.IsWeight ρ ∧
      (∃ M, ∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R ≤ M) ∧
      (∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R = 1) ∧
      ¬ GppUnitaryHologram.IsNormalizable ρ := by
  have hre : ρ.re = 1 / 2 := strip_of_riemannHypothesis hRH ρ hρ
  refine ⟨hre, GppUnitaryWeights.isWeight_of_re hre, ?_, ?_, ?_⟩
  · exact (GppCesaroPrincipalSeriesSelector.eventually_bounded_iff_critical ρ.re).mpr hre
  · rw [hre]
    exact GppCesaroPrincipalSeriesSelector.eventually_cesaroMean_eq_one
  · rw [GppUnitaryHologram.isNormalizable_iff, hre]
    exact lt_irrefl _

/-- 3A' (`isWeightState_of_re`). Every point of the line is the weight of a
state of a unitary dilation action (one-dimensional model). -/
theorem isWeightState_of_re {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (U : ℝ → H →ₗᵢ[ℂ] H), GppConditionalWeightState.IsWeightState U ρ := by
  refine ⟨ℂ, inferInstance, inferInstance, fun a =>
    { toLinearMap := LinearMap.lsmul ℂ ℂ
        (if 0 < a then GppScaleMass.dilationCharacter ρ a else 1)
      norm_map' := fun x => by
        by_cases ha : 0 < a
        · simp only [LinearMap.lsmul_apply, smul_eq_mul, if_pos ha, norm_mul,
            GppScaleMass.critical_line_dilation_unitary h a, one_mul]
        · simp [ha] }, 1, one_ne_zero, fun a ha => ?_⟩
  simp [ha]

/-- 3B (`counted_is_hole`). A counted state in the strip is a hole, of
order exactly its multiplicity. -/
theorem counted_is_hole {ρ : ℂ} (h : 0 < zeroMult ρ) (hρ : ρ ∈ strip) :
    ρ ∈ nontrivialZeros ∧ HoleOrderGE ρ (zeroMult ρ) := by
  have hz : riemannZeta ρ = 0 := (isHole_iff hρ).mp ((holeOrder_iff hρ 1).mpr h)
  exact ⟨⟨hz, hρ.1, hρ.2⟩, (holeOrder_iff hρ _).mpr le_rfl⟩

/-- 3C (`holes_countable`). There are only countably many holes. -/
theorem holes_countable : nontrivialZeros.Countable := by
  have hfin : ∀ n : ℕ, {ρ ∈ nontrivialZeros | ‖ρ‖ ≤ n}.Finite := fun n =>
    (finite_zeros_xi n).subset fun ρ hρ =>
      ⟨hρ.2, (GppXiReflection.xi_eq_zero_iff_nontrivial ρ).mpr hρ.1⟩
  have hunion : nontrivialZeros = ⋃ n : ℕ, {ρ ∈ nontrivialZeros | ‖ρ‖ ≤ n} := by
    ext ρ
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · intro hρ
      obtain ⟨n, hn⟩ := exists_nat_gt ‖ρ‖
      exact ⟨n, hρ, hn.le⟩
    · rintro ⟨n, hρ, -⟩
      exact hρ
  rw [hunion]
  exact countable_iUnion fun n => (hfin n).countable

/-- 3C' (`continuum_of_weights`). The full unitary theory also carries the
continuous principal series: every point of the line is a weight. -/
theorem continuum_of_weights :
    {ρ : ℂ | ρ.re = 1 / 2} ⊆ {ρ | GppUnitaryWeights.IsWeight ρ} :=
  fun _ h => GppUnitaryWeights.isWeight_of_re h

/-- 3D (`hole_count_unitary`). The unitary count, assembled. -/
theorem hole_count_unitary (hRH : RiemannHypothesis) :
    (∀ ρ ∈ nontrivialZeros, ρ.re = 1 / 2 ∧ GppUnitaryWeights.IsWeight ρ ∧
      (∃ M, ∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R ≤ M) ∧
      (∀ᶠ R in atTop, GppCesaroPrincipalSeriesSelector.cesaroMean ρ.re R = 1) ∧
      ¬ GppUnitaryHologram.IsNormalizable ρ) ∧
    (∀ ρ ∈ strip, 0 < zeroMult ρ → ρ ∈ nontrivialZeros ∧ HoleOrderGE ρ (zeroMult ρ)) ∧
    nontrivialZeros.Countable :=
  ⟨fun _ρ hρ => hole_is_state hRH hρ,
   fun _ρ hρ h => counted_is_hole h hρ,
   holes_countable⟩

end GppRiemannCFTThm7

#print axioms GppRiemannCFTThm7.hole_is_state
#print axioms GppRiemannCFTThm7.isWeightState_of_re
#print axioms GppRiemannCFTThm7.counted_is_hole
#print axioms GppRiemannCFTThm7.holes_countable
#print axioms GppRiemannCFTThm7.continuum_of_weights
