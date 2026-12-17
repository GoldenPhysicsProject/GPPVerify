import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Haar projection / gauge averaging (YM continuum lane, Y2)

Queued as Y2 in `ym-continuum-lane5-queue-2026-12-17.md`. Existing tree
modules do not cover this: `FinitePeterWeyl` is finite-abelian Fourier theory,
`HaarSelfDuality` is automorphism invariance of Haar measure,
`FourLiftHaarPeterWeyl` is one finite deck-group average. This module proves
the averaging projection itself, in two layers.

**Compact layer.** For a compact group `K` with normalized Haar measure `μ`
(`μ univ = 1`, stated in the hypotheses, not in a comment), the left-regular
average

`(P f) x = ∫ g, f (g⁻¹ * x) ∂μ`

satisfies `P f = fun _ => ∫ g, f g ∂μ` (`haarAvg_eq_integral`), hence
`P² = P` (`haarAvg_idempotent`), `P f = f` for invariant `f`
(`haarAvg_of_invariant`), the range of `P` is exactly the constants, which are
exactly the invariant functions (`haarAvg_range_iff_const`,
`invariant_iff_const`), `‖P f x‖ ≤ ∫ g, ‖f g‖ ∂μ`
(`norm_haarAvg_le`), and `P` is self-adjoint for the `L²(μ)` pairing on
arbitrary functions (`haarAvg_self_adjoint`). Right invariance and inversion
invariance of normalized Haar measure on a compact group are proved from
Mathlib's uniqueness of Haar measure on compact groups
(`map_mul_right_eq_self_of_compact`, `inv_eq_self_of_compact`); they are what
identify `∫ g, f g⁻¹ ∂μ` with `∫ g, f g ∂μ`.

**The unnormalized trap, exact.** Normalization is load-bearing. For any
finite left-invariant `μ`, `P² = (μ univ).toReal • P`
(`haarAvg_haarAvg`), so with unnormalized Haar measure of total mass `c`
(e.g. `dθ` on `U(1)`, mass `2π`) one gets `P² = c • P`, not `P² = P`;
`haarAvg_idempotent_iff_mass_one` says idempotence on a function with nonzero
average forces mass `1`. The finite counting-measure instance
`haarAvg_count_haarAvg_count` gives `P² = |K| • P` concretely. A proof of
idempotence that never uses `μ univ = 1` has a hole; here the mass appears in
the statement.

**Finite gauge layer.** For a finite gauge group `Γ` acting on a configuration
space `X`, `gaugeAvg F x = (∑ h, F (h⁻¹ • x)) / |Γ|` is the projection onto
gauge-invariant functions: it is invariant, idempotent, fixes exactly the
invariant functions, its range is the invariant functions, and it commutes
with every linear operator commuting with the gauge action
(`gaugeAvg_commutes`) — in particular a gauge-invariant transfer matrix. The
unnormalized sum obeys `P² = |Γ| • P` (`gaugeAvgUnnorm_sq`).

## Scope

Pointwise functions `K → ℂ` / `X → ℂ`; no continuity or measurability
hypothesis is needed for the identities above (Bochner integral conventions
included), and none is imposed. The `L²` closure, the conditional-expectation
identification `E[F | invariants] = P_gauge F`, and the compact gauge group
`K^V` acting on link configurations are not stated here; the finite gauge
layer and the compact self-averaging layer are the pieces proved.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate NNReal ENNReal

namespace GppHaarGaugeProjection

section CompactGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)

/-- The left-regular Haar average `(P f) x = ∫ g, f (g⁻¹ * x) ∂μ`. -/
noncomputable def haarAvg (f : K → ℂ) (x : K) : ℂ :=
  ∫ g, f (g⁻¹ * x) ∂μ

variable [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- Averaging a constant multiplies it by the total mass. This is where
normalization enters. -/
theorem haarAvg_const (c : ℂ) (x : K) :
    haarAvg μ (fun _ => c) x = (μ Set.univ).toReal • c := by
  simp [haarAvg, integral_const, Measure.real]

omit [CompactSpace K] [IsFiniteMeasure μ] in
/-- The average is invariant under the left-regular action. Only left
invariance of `μ` is used. -/
theorem haarAvg_invariant (f : K → ℂ) (a x : K) :
    haarAvg μ f (a⁻¹ * x) = haarAvg μ f x := by
  unfold haarAvg
  have hfun : (fun g => f (g⁻¹ * (a⁻¹ * x))) =
      fun g => (fun h => f (h⁻¹ * x)) (a * g) := by
    funext g
    simp [mul_inv_rev, mul_assoc]
  rw [hfun]
  exact integral_mul_left_eq_self (fun h => f (h⁻¹ * x)) a

omit [CompactSpace K] [IsFiniteMeasure μ] in
/-- The average is the constant `∫ g, f g⁻¹ ∂μ`. -/
theorem haarAvg_eq_const (f : K → ℂ) :
    haarAvg μ f = fun _ => ∫ g, f g⁻¹ ∂μ := by
  funext x
  have h := haarAvg_invariant μ f x⁻¹ 1
  simp only [inv_inv, mul_one] at h
  rw [h]
  simp [haarAvg]

/-- **The unnormalized trap, exact:** `P² = (μ univ).toReal • P` for any
finite left-invariant `μ`. With unnormalized Haar measure of mass `c` this is
`P² = c • P`; idempotence is exactly the normalization `μ univ = 1`. -/
theorem haarAvg_haarAvg (f : K → ℂ) :
    haarAvg μ (haarAvg μ f) = (μ Set.univ).toReal • haarAvg μ f := by
  funext x
  rw [haarAvg_eq_const μ f]
  rw [haarAvg_const]
  simp [Pi.smul_apply]

/-- Idempotence on a function with nonzero average forces total mass `1`:
normalization cannot be dropped or proved around. -/
theorem haarAvg_idempotent_iff_mass_one (f : K → ℂ) (hf : haarAvg μ f ≠ 0) :
    haarAvg μ (haarAvg μ f) = haarAvg μ f ↔ (μ Set.univ).toReal = 1 := by
  rw [haarAvg_haarAvg]
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, haarAvg μ f x ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hf (funext hall)
    have hx' := congrFun h x
    simp only [Pi.smul_apply] at hx'
    have hmul : ((μ Set.univ).toReal : ℂ) * haarAvg μ f x = 1 * haarAvg μ f x := by
      rw [Complex.real_smul] at hx'
      rw [hx', one_mul]
    have hcoe : ((μ Set.univ).toReal : ℂ) = 1 :=
      mul_right_cancel₀ hx hmul
    exact_mod_cast hcoe
  · intro h
    rw [h, one_smul]

/-- **Finite trap control:** averaging against counting measure on a finite
group gives `P² = |K| • P`, not `P² = P`. -/
theorem haarAvg_count_haarAvg_count [Fintype K] (f : K → ℂ) :
    haarAvg (Measure.count) (haarAvg (Measure.count) f) =
      (Fintype.card K : ℝ) • haarAvg (Measure.count) f := by
  have h := haarAvg_haarAvg (μ := (Measure.count : Measure K)) f
  have hmass : ((Measure.count : Measure K) Set.univ).toReal =
      (Fintype.card K : ℝ) := by
    simp [Measure.count_univ]
  rwa [hmass] at h

section Normalized

variable [IsProbabilityMeasure μ]

/-- **Idempotence under normalization** `μ univ = 1`: `P² = P`. -/
theorem haarAvg_idempotent (f : K → ℂ) :
    haarAvg μ (haarAvg μ f) = haarAvg μ f := by
  rw [haarAvg_haarAvg]
  simp

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- The average fixes invariant functions. Normalization is used: the
integrand is the constant `f x`, and its integral is `f x` because the mass
is `1`. -/
theorem haarAvg_of_invariant {f : K → ℂ} (hf : ∀ a x, f (a⁻¹ * x) = f x) :
    haarAvg μ f = f := by
  funext x
  unfold haarAvg
  simp_rw [hf]
  simp [integral_const]

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] in
/-- Invariant functions on a group are exactly the constants. -/
theorem invariant_iff_const (h : K → ℂ) :
    (∀ a x, h (a⁻¹ * x) = h x) ↔ ∃ c, h = fun _ => c := by
  constructor
  · intro hh
    refine ⟨h 1, funext fun x => ?_⟩
    have := hh x⁻¹ 1
    simpa using this
  · rintro ⟨c, rfl⟩ a x
    rfl

/-- The range of the normalized average is exactly the constants, i.e.
exactly the invariant functions. -/
theorem haarAvg_range_iff_const (h : K → ℂ) :
    (∃ f, haarAvg μ f = h) ↔ ∃ c, h = fun _ => c := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨∫ g, f g⁻¹ ∂μ, haarAvg_eq_const μ f⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ => c, funext fun x => ?_⟩
    rw [haarAvg_const]
    simp

end Normalized

section HaarProbability

variable [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- **Right invariance from compactness.** Normalized Haar measure on a
compact group is right-invariant: the right translate is a left-invariant
measure, hence a scalar multiple of `μ` by uniqueness on compact groups, and
the scalar is `1` because both have total mass `1`. -/
theorem map_mul_right_eq_self_of_compact (g : K) :
    Measure.map (· * g) μ = μ := by
  set ν : Measure K := Measure.map (· * g) μ with hνdef
  have hνuniv : ν Set.univ = 1 := by
    rw [hνdef, Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ
  have : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact ENNReal.one_lt_top⟩
  have hν := isMulInvariant_eq_smul_of_compactSpace ν μ
  have huniv : ν Set.univ = μ Set.univ := by rw [hνuniv, measure_univ]
  rw [hν] at huniv
  simp only [Measure.smul_apply, measure_univ] at huniv
  have hc : haarScalarFactor ν μ = 1 := by
    have h1 : ((haarScalarFactor ν μ : ℝ≥0) : ℝ≥0∞) = 1 := by simpa using huniv
    exact_mod_cast h1
  rw [hν, hc, one_smul]

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- **Inversion invariance from compactness.** Normalized Haar measure on a
compact group is invariant under inversion: `μ.inv` is left-invariant once
right invariance is known, hence a scalar multiple of `μ`, and the scalar is
`1` by total mass. -/
theorem inv_eq_self_of_compact : μ.inv = μ := by
  have : μ.IsMulRightInvariant :=
    ⟨fun g => map_mul_right_eq_self_of_compact μ g⟩
  have huniv : μ.inv Set.univ = 1 := by
    rw [Measure.inv_apply, Set.inv_univ]
    exact measure_univ
  have : IsFiniteMeasure μ.inv := ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
  have hν := isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have hmass : μ.inv Set.univ = μ Set.univ := by rw [huniv, measure_univ]
  rw [hν] at hmass
  simp only [Measure.smul_apply, measure_univ] at hmass
  have hc : haarScalarFactor μ.inv μ = 1 := by
    have h1 : ((haarScalarFactor μ.inv μ : ℝ≥0) : ℝ≥0∞) = 1 := by simpa using hmass
    exact_mod_cast h1
  rw [hν, hc, one_smul]

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- Inversion does not change the integral against normalized Haar measure
on a compact group. -/
theorem integral_inv_eq (f : K → ℂ) :
    ∫ g, f g⁻¹ ∂μ = ∫ g, f g ∂μ := by
  have : μ.IsInvInvariant := ⟨inv_eq_self_of_compact μ⟩
  exact integral_inv_eq_self f μ

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- **The projection formula:** `P f = (∫ g, f g ∂μ) • 1`. -/
theorem haarAvg_eq_integral (f : K → ℂ) :
    haarAvg μ f = fun _ => ∫ g, f g ∂μ := by
  rw [haarAvg_eq_const μ f, integral_inv_eq μ f]

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- **Norm bound:** `‖P f x‖ ≤ ∫ g, ‖f g‖ ∂μ`, constant `1`. -/
theorem norm_haarAvg_le (f : K → ℂ) (x : K) :
    ‖haarAvg μ f x‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  have h : haarAvg μ f x = ∫ g, f g ∂μ := by
    rw [haarAvg_eq_integral μ f]
  rw [h]
  exact norm_integral_le_integral_norm f

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- **Self-adjointness** for the `L²(μ)` pairing:
`∫ conj (P f) * h = ∫ conj f * (P h)`. -/
theorem haarAvg_self_adjoint (f h : K → ℂ) :
    ∫ x, conj (haarAvg μ f x) * h x ∂μ =
      ∫ x, conj (f x) * haarAvg μ h x ∂μ := by
  simp_rw [haarAvg_eq_integral μ f, haarAvg_eq_integral μ h]
  rw [integral_const_mul, integral_mul_const, integral_conj]

end HaarProbability

end CompactGroup

section FiniteGauge

variable {X : Type*} (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ X]

/-- Finite gauge averaging: `P_gauge F x = (∑ h, F (h⁻¹ • x)) / |Γ|`. -/
noncomputable def gaugeAvg (F : X → ℂ) (x : X) : ℂ :=
  (∑ h : Γ, F (h⁻¹ • x)) / (Fintype.card Γ : ℂ)

/-- The unnormalized finite gauge sum, for the trap control. -/
noncomputable def gaugeAvgUnnorm (F : X → ℂ) (x : X) : ℂ :=
  ∑ h : Γ, F (h⁻¹ • x)

theorem gaugeAvgUnnorm_invariant (F : X → ℂ) (a : Γ) (x : X) :
    gaugeAvgUnnorm Γ F (a⁻¹ • x) = gaugeAvgUnnorm Γ F x := by
  unfold gaugeAvgUnnorm
  have hterm : ∀ h : Γ, F (h⁻¹ • a⁻¹ • x) = F ((a * h)⁻¹ • x) := by
    intro h
    rw [smul_smul, mul_inv_rev]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft a) (fun h => F (h⁻¹ • x))

/-- **Finite trap:** the unnormalized gauge sum obeys `P² = |Γ| • P`. The
division by `|Γ|` in `gaugeAvg` is load-bearing. -/
theorem gaugeAvgUnnorm_sq (F : X → ℂ) :
    gaugeAvgUnnorm Γ (gaugeAvgUnnorm Γ F) =
      (Fintype.card Γ : ℂ) • gaugeAvgUnnorm Γ F := by
  funext x
  have hsum : gaugeAvgUnnorm Γ (gaugeAvgUnnorm Γ F) x =
      ∑ _h : Γ, gaugeAvgUnnorm Γ F x :=
    Finset.sum_congr rfl fun h _ => gaugeAvgUnnorm_invariant Γ F h x
  rw [hsum, Finset.sum_const, Finset.card_univ, Pi.smul_apply, nsmul_eq_mul,
    smul_eq_mul]

/-- The gauge average is gauge-invariant. -/
theorem gaugeAvg_invariant (F : X → ℂ) (a : Γ) (x : X) :
    gaugeAvg Γ F (a⁻¹ • x) = gaugeAvg Γ F x := by
  unfold gaugeAvg
  congr 1
  have hterm : ∀ h : Γ, F (h⁻¹ • a⁻¹ • x) = F ((a * h)⁻¹ • x) := by
    intro h
    rw [smul_smul, mul_inv_rev]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft a) (fun h => F (h⁻¹ • x))

/-- The gauge average fixes gauge-invariant functions. The division by
`|Γ|` is used here. -/
theorem gaugeAvg_of_invariant {F : X → ℂ} (hF : ∀ (h : Γ) (x : X), F (h⁻¹ • x) = F x) :
    gaugeAvg Γ F = F := by
  have : Nonempty Γ := ⟨1⟩
  funext x
  unfold gaugeAvg
  simp_rw [hF]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Γ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  field_simp

/-- **Idempotence:** `P_gauge² = P_gauge`. -/
theorem gaugeAvg_idempotent (F : X → ℂ) :
    gaugeAvg Γ (gaugeAvg Γ F) = gaugeAvg Γ F :=
  gaugeAvg_of_invariant Γ (fun h x => gaugeAvg_invariant Γ F h x)

/-- The range of the gauge average is exactly the gauge-invariant
functions. -/
theorem gaugeAvg_range_iff_invariant (H : X → ℂ) :
    (∃ F, gaugeAvg Γ F = H) ↔ ∀ (h : Γ) (x : X), H (h⁻¹ • x) = H x := by
  constructor
  · rintro ⟨F, rfl⟩ h x
    exact gaugeAvg_invariant Γ F h x
  · intro hH
    exact ⟨H, gaugeAvg_of_invariant Γ hH⟩

/-- **Commutation with gauge-invariant operators.** Any linear operator
commuting with every gauge translation commutes with the gauge average; in
particular a gauge-invariant transfer matrix does. -/
theorem gaugeAvg_commutes (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hT : ∀ (h : Γ) (F : X → ℂ),
      T (fun x => F (h⁻¹ • x)) = fun x => T F (h⁻¹ • x))
    (F : X → ℂ) :
    T (gaugeAvg Γ F) = gaugeAvg Γ (T F) := by
  have key : ∀ G : X → ℂ, gaugeAvg Γ G =
      (Fintype.card Γ : ℂ)⁻¹ • ∑ h : Γ, (fun x => G (h⁻¹ • x)) := by
    intro G
    funext x
    simp [gaugeAvg, Finset.sum_apply, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  rw [key F, key (T F), map_smul, _root_.map_sum]
  congr 1
  exact Finset.sum_congr rfl fun h _ => hT h F

end FiniteGauge

end GppHaarGaugeProjection
