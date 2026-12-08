/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.IdeleClassGroupQ
import GppVerify.RiemannHypothesis.IdeleFundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# The idèle measure `d^×x ⊗ Haar(𝔸_fˣ)` and the unfolding over `ℚˣ`

`Idele = ℝˣ × 𝔸_fˣ` carries the product measure `μ = hInf ⊗ hFin`, where `hInf = dx/|x|` on `ℝˣ` and `hFin` is a
Haar measure on `𝔸_fˣ`.

* `hInf`: the multiplicative Haar measure of `ℝˣ`, `σ`-finite and left-invariant
  (`hInf_map_mul`, from `Real.map_volume_mul_left`).
* `𝔸_fˣ` is `σ`-compact: it is the countable union `⋃_{q ∈ ℚˣ} q · ∏ℤ_p^×` of compact translates
  (`afUnits_eq_iUnion`, which is `exists_diag_mul_fundDom`), so `hFin` is `σ`-finite.
* `muIdele := hInf.prod hFin` is left-invariant for the idèle group, in particular for `diag q`.
* **`isFundamentalDomain_fundDom`**: `fundDom = ℝ₊ × ∏ℤ_p^×` is a fundamental domain for the action of `ℚˣ` on the
  idèles by `diag`, for `muIdele` (strictly: `existsUnique_diag_mul_fundDom`).
* **`integral_idele_eq_tsum`**: for `F` integrable, `∫_{𝔸ˣ} F dμ = Σ_{q ∈ ℚˣ} ∫_{fundDom} F(diag q · d) dμ(d)`.
-/

open MeasureTheory Set ENNReal MeasureTheory.Measure IsDedekindDomain

namespace GppIdeleQ

/-- `Units.val : ℝˣ → ℝ` is a measurable embedding. -/
theorem measurableEmbedding_units_val : MeasurableEmbedding (Units.val : ℝˣ → ℝ) where
  injective := Units.val_injective
  measurable := comap_measurable _
  measurableSet_image' := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := hS
    have : (Units.val : ℝˣ → ℝ) '' (Units.val ⁻¹' A) = A ∩ {x | x ≠ 0} := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.ne_zero⟩
      · rintro ⟨hx, hx0⟩; exact ⟨Units.mk0 x hx0, hx, rfl⟩
    rw [this]
    exact hA.inter (measurableSet_singleton 0).compl

/-- The multiplicative Haar measure `dx/|x|` on `ℝˣ`, transported from the line along `Units.val`. -/
noncomputable def hInf : Measure ℝˣ :=
  Measure.comap (Units.val : ℝˣ → ℝ) ((volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹))

/-- The density `ofReal (1/|y|)` scales by `|c|` under `y ↦ c y`. -/
theorem density_mul (c y : ℝ) (hc : c ≠ 0) :
    ENNReal.ofReal (|y|⁻¹) = ENNReal.ofReal |c| * ENNReal.ofReal (|c * y|⁻¹) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hc), one_mul]

/-- `dx/|x|` on the line is invariant under multiplication by a nonzero real. -/
theorem withDensity_inv_abs_invariant (c : ℝ) (hc : c ≠ 0) {T : Set ℝ} (hT : MeasurableSet T) :
    ((volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹)) ((c * ·) ⁻¹' T) =
      ((volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹)) T := by
  have hm : Measurable (fun x : ℝ => c * x) := measurable_const_mul c
  have hG : Measurable fun x : ℝ => ENNReal.ofReal (|x|⁻¹) := by fun_prop
  rw [withDensity_apply _ (hm hT), withDensity_apply _ hT]
  have h1 : ∫⁻ y in (c * ·) ⁻¹' T, ENNReal.ofReal (|y|⁻¹) =
      ENNReal.ofReal |c| * ∫⁻ y in (c * ·) ⁻¹' T, ENNReal.ofReal (|c * y|⁻¹) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun y => density_mul c y hc
  rw [h1, ← setLIntegral_map hT hG hm, Real.map_volume_mul_left hc, Measure.restrict_smul, lintegral_smul_measure]
  rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 hc)]
  simp

instance : SigmaFinite ((volume : Measure ℝ).withDensity fun x : ℝ => ENNReal.ofReal (|x|⁻¹)) := by
  infer_instance

theorem sigmaFinite_hInf : SigmaFinite hInf := by
  refine SigmaFinite.of_map hInf measurableEmbedding_units_val.measurable.aemeasurable ?_
  unfold hInf
  rw [measurableEmbedding_units_val.map_comap]
  infer_instance

theorem measurable_val_units : Measurable (Units.val : ℝˣ → ℝ) := measurableEmbedding_units_val.measurable

theorem measurable_const_mul_units (c : ℝˣ) : Measurable (fun x : ℝˣ => c * x) := by
  refine measurable_comap_iff.2 ?_
  have : ((Units.val : ℝˣ → ℝ) ∘ fun x : ℝˣ => c * x) = fun x : ℝˣ => (c : ℝ) * (x : ℝ) := by
    funext x; simp
  rw [this]
  exact (measurable_const_mul (c : ℝ)).comp measurable_val_units

instance : MeasurableMul ℝˣ where
  measurable_const_mul := measurable_const_mul_units
  measurable_mul_const c := by
    simpa [mul_comm] using measurable_const_mul_units c

theorem hInf_map_mul (c : ℝˣ) : hInf.map (fun x : ℝˣ => c * x) = hInf := by
  ext S hS
  rw [Measure.map_apply (measurable_const_mul_units c) hS]
  unfold hInf
  rw [measurableEmbedding_units_val.comap_apply, measurableEmbedding_units_val.comap_apply]
  have himg : (Units.val : ℝˣ → ℝ) '' ((fun x : ℝˣ => c * x) ⁻¹' S) =
      (fun y : ℝ => (c : ℝ) * y) ⁻¹' ((Units.val : ℝˣ → ℝ) '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c * x, hx, by simp⟩
    · rintro ⟨z, hz, hzy⟩
      refine ⟨c⁻¹ * z, ?_, ?_⟩
      · simpa using hz
      · have hzy' : (z : ℝ) = (c : ℝ) * y := hzy
        simp [Units.val_mul]
        rw [hzy']
        field_simp
  rw [himg]
  exact withDensity_inv_abs_invariant (c : ℝ) c.ne_zero
    (measurableEmbedding_units_val.measurableSet_image' hS)

instance : hInf.IsMulLeftInvariant := ⟨hInf_map_mul⟩


/-! ### The finite idèles -/

noncomputable instance : MeasurableSpace Afˣ := borel _

instance : BorelSpace Afˣ := ⟨rfl⟩

instance : Countable ℚˣ := Units.val_injective.countable

/-- `𝔸_fˣ = ⋃_{q ∈ ℚˣ} q · ∏_p ℤ_p^×` (class number one for `ℚ`). -/
theorem afUnits_eq_iUnion : (Set.univ : Set Afˣ) =
    ⋃ q : ℚˣ, (fun u : Afˣ => FiniteAdeleRing.unitEmbedding ℤ ℚ q * u) '' (unitBall.units : Set Afˣ) := by
  ext b
  simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
  obtain ⟨q, d, hd, h⟩ := exists_diag_mul_fundDom ((1 : ℝˣ), b)
  refine ⟨q, d.2, hd.2, ?_⟩
  have := congrArg Prod.snd h
  simpa [diag] using this.symm

instance : SigmaCompactSpace Afˣ := by
  refine SigmaCompactSpace.of_countable
    (Set.range fun q : ℚˣ =>
      (fun u : Afˣ => FiniteAdeleRing.unitEmbedding ℤ ℚ q * u) '' (unitBall.units : Set Afˣ))
    (Set.countable_range _) ?_ ?_
  · rintro K ⟨q, rfl⟩
    exact isCompact_unitIdeles.image (continuous_const.mul continuous_id)
  · rw [Set.sUnion_range]
    exact afUnits_eq_iUnion.symm

/-- A Haar measure on the finite idèles `𝔸_fˣ`. -/
noncomputable def hFin : Measure Afˣ := Measure.haarMeasure (Classical.arbitrary _)

instance : hFin.IsHaarMeasure := by unfold hFin; infer_instance

/-! ### The product measure and the action of `ℚˣ` -/

/-- The idèle measure `d^×x ⊗ Haar(𝔸_fˣ)` on `Idele = ℝˣ × 𝔸_fˣ`. -/
noncomputable def muIdele : Measure Idele := hInf.prod hFin

instance : SigmaFinite hInf := sigmaFinite_hInf

instance : muIdele.IsMulLeftInvariant := by unfold muIdele; infer_instance

theorem diag_injective : Function.Injective diag := by
  intro q q' h
  have h1 : diag (q / q') = 1 := by rw [map_div, h, div_self']
  have h2 : diag (q / q') ∈ fundDom := by rw [h1]; exact fundDomSub.one_mem
  exact div_eq_one.1 ((diag_mem_fundDom_iff _).1 h2)

instance : Countable diag.range :=
  Function.Surjective.countable (f := fun q : ℚˣ => (⟨diag q, q, rfl⟩ : diag.range))
    (fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩)

instance : MeasurableMul Idele where
  measurable_const_mul g :=
    ((measurable_const_mul g.1).comp measurable_fst).prodMk ((measurable_const_mul g.2).comp measurable_snd)
  measurable_mul_const g :=
    ((measurable_mul_const g.1).comp measurable_fst).prodMk ((measurable_mul_const g.2).comp measurable_snd)

/-- The principal idèles `diag.range` act on the idèles by left multiplication, preserving `muIdele`. -/
instance : MeasurableConstSMul diag.range Idele where
  measurable_const_smul g := by
    show Measurable fun a : Idele => (g : Idele) * a
    exact measurable_const_mul _

instance : SMulInvariantMeasure diag.range Idele muIdele where
  measure_preimage_smul g s hs := by
    show muIdele ((fun a : Idele => (g : Idele) * a) ⁻¹' s) = muIdele s
    exact measure_preimage_mul muIdele (g : Idele) s

theorem measurableSet_fundDom : MeasurableSet fundDom := by
  have h1 : MeasurableSet {x : ℝˣ | 0 < (x : ℝ)} :=
    measurableSet_Ioi.preimage measurable_val_units
  have h2 : MeasurableSet (unitBall.units : Set Afˣ) := isCompact_unitIdeles.isClosed.measurableSet
  exact h1.prod h2

/-- **`ℝ₊ × ∏ℤ_p^×` is a fundamental domain for the principal idèles `ℚˣ = diag.range`**, for the idèle measure. -/
theorem isFundamentalDomain_fundDom : IsFundamentalDomain diag.range fundDom muIdele where
  nullMeasurableSet := measurableSet_fundDom.nullMeasurableSet
  ae_covers := by
    refine Filter.Eventually.of_forall fun a => ?_
    obtain ⟨q, d, hd, h⟩ := exists_diag_mul_fundDom a
    refine ⟨(⟨diag q, q, rfl⟩ : diag.range)⁻¹, ?_⟩
    show ((diag q)⁻¹ : Idele) * a ∈ fundDom
    rw [h, inv_mul_cancel_left]
    exact hd
  aedisjoint := by
    intro g g' hne
    refine Disjoint.aedisjoint ?_
    simp only [Set.disjoint_left]
    rintro a ⟨d, hd, rfl⟩ ⟨d', hd', h⟩
    obtain ⟨q, hq⟩ := g.2
    obtain ⟨q', hq'⟩ := g'.2
    refine hne (Subtype.ext ?_)
    have hh : (g : Idele) * d = (g' : Idele) * d' := h.symm
    rw [← hq, ← hq'] at hh
    rw [← hq, ← hq', diag_eq_of_mul_mem_fundDom hd hd' hh]

/-- `ℚˣ ≃ diag.range`, `q ↦ diag q`. -/
noncomputable def ratEquiv : ℚˣ ≃ diag.range :=
  Equiv.ofBijective (fun q : ℚˣ => (⟨diag q, q, rfl⟩ : diag.range))
    ⟨fun _ _ h => diag_injective (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩

theorem ratEquiv_inv_apply (q : ℚˣ) :
    ((ratEquiv (Equiv.inv ℚˣ q))⁻¹ : diag.range) = ⟨diag q, q, rfl⟩ := by
  apply Subtype.ext
  show ((diag q⁻¹)⁻¹ : Idele) = diag q
  rw [map_inv, inv_inv]

/-- **The unfolding identity over `ℚˣ`:** `∫_{𝔸ˣ} F dμ = Σ_{q ∈ ℚˣ} ∫_{ℝ₊ × ∏ℤ_p^×} F(diag q · d) dμ(d)`. -/
theorem integral_idele_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Idele → E)
    (hF : Integrable F muIdele) :
    ∫ a, F a ∂muIdele = ∑' q : ℚˣ, ∫ d in fundDom, F (diag q * d) ∂muIdele := by
  have h := isFundamentalDomain_fundDom.integral_eq_tsum' F hF
  rw [h]
  rw [← ratEquiv.tsum_eq, ← (Equiv.inv ℚˣ).tsum_eq]
  refine tsum_congr fun q => ?_
  rw [ratEquiv_inv_apply]
  rfl

end GppIdeleQ

#print axioms GppIdeleQ.hInf_map_mul
#print axioms GppIdeleQ.sigmaFinite_hInf
#print axioms GppIdeleQ.afUnits_eq_iUnion
#print axioms GppIdeleQ.isFundamentalDomain_fundDom
#print axioms GppIdeleQ.ratEquiv_inv_apply
#print axioms GppIdeleQ.integral_idele_eq_tsum
