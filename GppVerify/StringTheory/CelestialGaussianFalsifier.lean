/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# F1: the Gaussian factor and celestial coefficient uniqueness

Falsifier F1 of the "Why String Theory Works" v5 Lean queue (bridge entry 2026-12-16, 21:23 EST,
with the sign corrected in the entry of 2026-12-17, 05:00 EST).

The Gaussian factor is
`G(Δ₁, Δ₂, Δ₃) = exp((Δ₁ - 1)² + (Δ₂ - 1)² + (Δ₃ - 1)²)`.
On the principal series `Δᵢ = 1 + i xᵢ` each `(Δᵢ - 1)² = - xᵢ²`, so `G = exp(-(x₁² + x₂² + x₃²))`,
which is bounded by `1` and decays. The shadow involution `Δᵢ ↦ 2 - Δᵢ`, in each variable
separately, fixes each `(Δᵢ - 1)²`, so `G` is invariant.

## Statements

* `G` is entire (`G_differentiable`, and in each variable), invariant under the shadow involution
  in each variable (`G_shadow₁₂₃`), has the closed form `exp(-(x₁² + x₂² + x₃²))` on the principal
  series (`G_principal`), is bounded by `1` there (`norm_G_principal_le_one`), tends to `0` along
  a principal-series direction (`G_principal_tendsto_zero`), and `G 2 1 1 = exp 1 ≠ 1`
  (`G_two_one_one`, `G_ne_one`), so multiplying by `G` changes a coefficient.
* `CoefficientHypotheses κ C`: the three hypotheses of the uniqueness statement as restated in the
  queue — meromorphy in each variable, shadow covariance with weights `κ`, boundedness on the
  principal series. `coefficientHypotheses_mul_G`: `C · G` satisfies them whenever `C` does.
* `not_unique_under_basic_hypotheses`: the constant `1` and `G` both satisfy
  `CoefficientHypotheses` for the trivial weights and differ, so these hypotheses leave the
  coefficient undetermined (`not_uniquenessUnder_basic`).
* `SoftResidue`, `SoftLimits`: the soft-limit clause. At `Δ₁ → 1 - k` the residue of the
  coefficient is a prescribed normalisation `N k`. `soft_residue_excludes_gaussian` proves that if
  both `C` and `C · G` carry the same residue and `G` differs from `1` at the evaluation point, the
  residue there is `0`; `soft_residue_zero_excludes_gaussian` instantiates it at `k = 0`,
  `(Δ₂, Δ₃) = (2, 1)`.
* `not_uniquenessUnder_softLimits_zero`: soft limits in the first variable with zero
  normalisation exclude nothing. The constant `1` and `G` both satisfy the basic hypotheses and
  both carry residue `0` at every `Δ₁ = 1 - k`, since `(a - (1 - k)) · F a → 0` for every
  continuous `F`.

A uniqueness statement with discriminating power needs nonzero soft normalisations in every
variable together with OPE residue matching; v5's celestial bootstrap conjecture additionally
carries conformal covariance, the principal-series spectrum and crossing. That statement is routed
with C3 and is not defined in this file.
-/

open Complex Filter Topology

namespace GppCelestialGaussian

/-- The Gaussian factor `exp((Δ₁-1)² + (Δ₂-1)² + (Δ₃-1)²)`. -/
noncomputable def G (a b c : ℂ) : ℂ := cexp ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2)

/-! ## Analyticity -/

theorem G_differentiable : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => G p.1 p.2.1 p.2.2) := by
  unfold G
  fun_prop

theorem G_differentiable₁ (b c : ℂ) : Differentiable ℂ (fun a => G a b c) := by
  unfold G; fun_prop

theorem G_differentiable₂ (a c : ℂ) : Differentiable ℂ (fun b => G a b c) := by
  unfold G; fun_prop

theorem G_differentiable₃ (a b : ℂ) : Differentiable ℂ (fun c => G a b c) := by
  unfold G; fun_prop

theorem G_meromorphic₁ (b c : ℂ) : Meromorphic (fun a => G a b c) :=
  fun x => (Differentiable.analyticAt (G_differentiable₁ b c) x).meromorphicAt

theorem G_meromorphic₂ (a c : ℂ) : Meromorphic (fun b => G a b c) :=
  fun x => (Differentiable.analyticAt (G_differentiable₂ a c) x).meromorphicAt

theorem G_meromorphic₃ (a b : ℂ) : Meromorphic (fun c => G a b c) :=
  fun x => (Differentiable.analyticAt (G_differentiable₃ a b) x).meromorphicAt

/-! ## Shadow invariance, `Δᵢ ↦ 2 - Δᵢ` in each variable separately -/

theorem G_shadow₁ (a b c : ℂ) : G (2 - a) b c = G a b c := by
  unfold G; congr 1; ring

theorem G_shadow₂ (a b c : ℂ) : G a (2 - b) c = G a b c := by
  unfold G; congr 1; ring

theorem G_shadow₃ (a b c : ℂ) : G a b (2 - c) = G a b c := by
  unfold G; congr 1; ring

/-! ## The principal series `Δ = 1 + i x` -/

theorem G_principal (x y z : ℝ) :
    G (1 + x * I) (1 + y * I) (1 + z * I) = ((Real.exp (-(x ^ 2 + y ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  unfold G
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  simp [I_sq]
  ring

theorem norm_G_principal (x y z : ℝ) :
    ‖G (1 + x * I) (1 + y * I) (1 + z * I)‖ = Real.exp (-(x ^ 2 + y ^ 2 + z ^ 2)) := by
  rw [G_principal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_G_principal_le_one (x y z : ℝ) :
    ‖G (1 + x * I) (1 + y * I) (1 + z * I)‖ ≤ 1 := by
  rw [norm_G_principal, Real.exp_le_one_iff]
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- Decay along a principal-series direction. -/
theorem G_principal_tendsto_zero (y z : ℝ) :
    Tendsto (fun t : ℝ => G (1 + t * I) (1 + y * I) (1 + z * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_G_principal]
  refine Real.tendsto_exp_atBot.comp ?_
  refine tendsto_neg_atTop_atBot.comp ?_
  have h : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  simpa [add_assoc] using tendsto_atTop_add_const_right atTop (y ^ 2 + z ^ 2) h

/-! ## `G` differs from `1` -/

theorem G_two_one_one : G 2 1 1 = cexp 1 := by
  unfold G; norm_num

theorem G_ne_one : G 2 1 1 ≠ 1 := by
  rw [G_two_one_one]
  intro h
  have h2 : ‖cexp 1‖ = ‖(1 : ℂ)‖ := by rw [h]
  rw [Complex.norm_exp, norm_one] at h2
  simp at h2

/-! ## The hypotheses of the uniqueness statement -/

/-- Meromorphy in each variable separately. -/
def MeromorphicInEach (C : ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ b c, Meromorphic (fun a => C a b c)) ∧ (∀ a c, Meromorphic (fun b => C a b c)) ∧
    (∀ a b, Meromorphic (fun c => C a b c))

/-- Shadow covariance with weights `κ₁ κ₂ κ₃`, one per variable. -/
def ShadowCovariantWith (κ₁ κ₂ κ₃ : ℂ → ℂ → ℂ → ℂ) (C : ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ a b c, C (2 - a) b c = κ₁ a b c * C a b c) ∧
    (∀ a b c, C a (2 - b) c = κ₂ a b c * C a b c) ∧
    (∀ a b c, C a b (2 - c) = κ₃ a b c * C a b c)

/-- Boundedness on the principal series `Δᵢ = 1 + i xᵢ`. -/
def PrincipalSeriesBounded (C : ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ x y z : ℝ, ‖C (1 + x * I) (1 + y * I) (1 + z * I)‖ ≤ M

/-- The hypotheses of the uniqueness statement as restated in the queue: meromorphy, shadow
covariance with weights `κ`, and principal-series boundedness. -/
structure CoefficientHypotheses (κ₁ κ₂ κ₃ : ℂ → ℂ → ℂ → ℂ) (C : ℂ → ℂ → ℂ → ℂ) : Prop where
  meromorphic : MeromorphicInEach C
  shadow : ShadowCovariantWith κ₁ κ₂ κ₃ C
  bounded : PrincipalSeriesBounded C

/-- Multiplication by `G` preserves every one of the three hypotheses, for every choice of weights. -/
theorem coefficientHypotheses_mul_G {κ₁ κ₂ κ₃ C : ℂ → ℂ → ℂ → ℂ}
    (h : CoefficientHypotheses κ₁ κ₂ κ₃ C) :
    CoefficientHypotheses κ₁ κ₂ κ₃ (fun a b c => C a b c * G a b c) where
  meromorphic := by
    obtain ⟨h1, h2, h3⟩ := h.meromorphic
    refine ⟨fun b c => ?_, fun a c => ?_, fun a b => ?_⟩
    · exact (h1 b c).mul (G_meromorphic₁ b c)
    · exact (h2 a c).mul (G_meromorphic₂ a c)
    · exact (h3 a b).mul (G_meromorphic₃ a b)
  shadow := by
    obtain ⟨s1, s2, s3⟩ := h.shadow
    refine ⟨fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
    · simp only [s1, G_shadow₁]; ring
    · simp only [s2, G_shadow₂]; ring
    · simp only [s3, G_shadow₃]; ring
  bounded := by
    obtain ⟨M, hM⟩ := h.bounded
    refine ⟨M, fun x y z => ?_⟩
    rw [norm_mul]
    calc ‖C (1 + x * I) (1 + y * I) (1 + z * I)‖ * ‖G (1 + x * I) (1 + y * I) (1 + z * I)‖
        ≤ ‖C (1 + x * I) (1 + y * I) (1 + z * I)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_G_principal_le_one x y z) (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hM x y z

/-- Trivial weights. -/
def one₃ : ℂ → ℂ → ℂ → ℂ := fun _ _ _ => 1

/-- The constant coefficient `1` satisfies the hypotheses with trivial weights. -/
theorem const_one_hypotheses : CoefficientHypotheses one₃ one₃ one₃ (fun _ _ _ => 1) where
  meromorphic := by
    refine ⟨fun b c => ?_, fun a c => ?_, fun a b => ?_⟩ <;>
      exact fun x => (analyticAt_const).meromorphicAt
  shadow := ⟨fun a b c => by simp [one₃], fun a b c => by simp [one₃], fun a b c => by simp [one₃]⟩
  bounded := ⟨1, fun x y z => by simp⟩

/-- `G` itself satisfies the hypotheses with trivial weights (as `1 · G`). -/
theorem G_hypotheses :
    CoefficientHypotheses one₃ one₃ one₃ (fun a b c => (1 : ℂ) * G a b c) :=
  coefficientHypotheses_mul_G const_one_hypotheses

/-- A coefficient that does not vanish at `(2, 1, 1)` is changed by multiplication by `G`. -/
theorem mul_G_ne {C : ℂ → ℂ → ℂ → ℂ} (h : C 2 1 1 ≠ 0) :
    (fun a b c => C a b c * G a b c) ≠ C := by
  intro heq
  have := congrFun (congrFun (congrFun heq 2) 1) 1
  have h2 : C 2 1 1 * (G 2 1 1 - 1) = 0 := by
    have : C 2 1 1 * G 2 1 1 = C 2 1 1 := this
    linear_combination this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h h3
  · exact G_ne_one (sub_eq_zero.mp h3)

/-- Under the three hypotheses alone the coefficient is not determined: `1` and `G` both satisfy
them with trivial weights and differ. -/
theorem not_unique_under_basic_hypotheses :
    ∃ C₁ C₂ : ℂ → ℂ → ℂ → ℂ,
      CoefficientHypotheses one₃ one₃ one₃ C₁ ∧ CoefficientHypotheses one₃ one₃ one₃ C₂ ∧
        C₁ ≠ C₂ := by
  refine ⟨fun _ _ _ => 1, fun a b c => (1 : ℂ) * G a b c, const_one_hypotheses, G_hypotheses, ?_⟩
  intro heq
  have := congrFun (congrFun (congrFun heq 2) 1) 1
  simp only [one_mul] at this
  exact G_ne_one this.symm

/-! ## Added hypotheses: soft limits -/

/-- Uniqueness of the coefficient under an extra hypothesis `Extra`, given the three basic ones. -/
def UniquenessUnder (κ₁ κ₂ κ₃ : ℂ → ℂ → ℂ → ℂ) (Extra : (ℂ → ℂ → ℂ → ℂ) → Prop) : Prop :=
  ∀ C₁ C₂, CoefficientHypotheses κ₁ κ₂ κ₃ C₁ → CoefficientHypotheses κ₁ κ₂ κ₃ C₂ →
    Extra C₁ → Extra C₂ → C₁ = C₂

/-- Uniqueness under the basic hypotheses alone is false. -/
theorem not_uniquenessUnder_basic : ¬ UniquenessUnder one₃ one₃ one₃ (fun _ => True) := by
  intro h
  obtain ⟨C₁, C₂, h1, h2, hne⟩ := not_unique_under_basic_hypotheses
  exact hne (h C₁ C₂ h1 h2 trivial trivial)

/-- The residue of `C` in the first variable at `Δ₁ = 1 - k` is the prescribed normalisation
`N b c`, for every value of the other two variables. -/
def SoftResidue (C : ℂ → ℂ → ℂ → ℂ) (k : ℕ) (N : ℂ → ℂ → ℂ) : Prop :=
  ∀ b c, Tendsto (fun a => (a - (1 - (k : ℂ))) * C a b c) (𝓝[≠] (1 - (k : ℂ))) (𝓝 (N b c))

/-- The soft-limit clause: a prescribed residue `N k` at every `Δ₁ = 1 - k`, `k = 0, 1, 2, …`. -/
def SoftLimits (C : ℂ → ℂ → ℂ → ℂ) (N : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ k : ℕ, SoftResidue C k (N k)

/-- If `C` and `C · G` carry the same soft residue at `Δ₁ = 1 - k`, then at every `(b, c)` where
`G (1 - k) b c ≠ 1` that residue is `0`. -/
theorem soft_residue_excludes_gaussian (C : ℂ → ℂ → ℂ → ℂ) (k : ℕ) (N : ℂ → ℂ → ℂ)
    (h₁ : SoftResidue C k N) (h₂ : SoftResidue (fun a b c => C a b c * G a b c) k N) (b c : ℂ)
    (hne : G (1 - (k : ℂ)) b c ≠ 1) : N b c = 0 := by
  have hG : Tendsto (fun a => G a b c) (𝓝[≠] (1 - (k : ℂ))) (𝓝 (G (1 - (k : ℂ)) b c)) :=
    ((G_differentiable₁ b c).continuous.tendsto _).mono_left nhdsWithin_le_nhds
  have hprod := (h₁ b c).mul hG
  have h2 : Tendsto (fun a => (a - (1 - (k : ℂ))) * C a b c * G a b c) (𝓝[≠] (1 - (k : ℂ)))
      (𝓝 (N b c)) := by
    refine (h₂ b c).congr fun a => ?_
    ring
  have := tendsto_nhds_unique hprod h2
  have h3 : N b c * (G (1 - (k : ℂ)) b c - 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd (sub_eq_zero.mp h4) hne

/-- At `k = 0`, `(Δ₂, Δ₃) = (2, 1)`: a nonzero soft residue at `Δ₁ → 1` excludes `C · G`. -/
theorem soft_residue_zero_excludes_gaussian (C : ℂ → ℂ → ℂ → ℂ) (N : ℂ → ℂ → ℂ)
    (h₁ : SoftResidue C 0 N) (h₂ : SoftResidue (fun a b c => C a b c * G a b c) 0 N) :
    N 2 1 = 0 := by
  refine soft_residue_excludes_gaussian C 0 N h₁ h₂ 2 1 ?_
  have : G (1 - ((0 : ℕ) : ℂ)) 2 1 = cexp 1 := by
    unfold G; norm_num
  rw [this]
  intro h
  have h2 : ‖cexp 1‖ = ‖(1 : ℂ)‖ := by rw [h]
  rw [Complex.norm_exp, norm_one] at h2
  simp at h2

/-- `(a - a₀) · F a → 0` as `a → a₀`, for continuous `F`. -/
theorem tendsto_sub_mul_zero (F : ℂ → ℂ) (hF : Continuous F) (a₀ : ℂ) :
    Tendsto (fun a => (a - a₀) * F a) (𝓝[≠] a₀) (𝓝 0) := by
  have hc : Continuous fun a => (a - a₀) * F a := (continuous_id.sub continuous_const).mul hF
  have h : Tendsto (fun a => (a - a₀) * F a) (𝓝 a₀) (𝓝 ((a₀ - a₀) * F a₀)) := hc.tendsto a₀
  rw [sub_self, zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A continuous coefficient carries soft residue `0` at every `Δ₁ = 1 - k`. -/
theorem softLimits_zero_of_continuous (C : ℂ → ℂ → ℂ → ℂ) (hC : ∀ b c, Continuous fun a => C a b c) :
    SoftLimits C (fun _ _ _ => 0) := fun _ b c =>
  tendsto_sub_mul_zero (fun a => C a b c) (hC b c) _

/-- Soft limits in the first variable with zero normalisation exclude nothing: the constant `1` and
`G` both satisfy the basic hypotheses and both carry soft residue `0` at every `Δ₁ = 1 - k`. -/
theorem not_uniquenessUnder_softLimits_zero :
    ¬ UniquenessUnder one₃ one₃ one₃ (fun C => SoftLimits C (fun _ _ _ => 0)) := by
  intro h
  obtain ⟨C₁, C₂, h1, h2, hne⟩ := not_unique_under_basic_hypotheses
  have hC₁ : SoftLimits (fun _ _ _ => (1 : ℂ)) (fun _ _ _ => 0) :=
    softLimits_zero_of_continuous _ fun _ _ => continuous_const
  have hC₂ : SoftLimits (fun a b c => (1 : ℂ) * G a b c) (fun _ _ _ => 0) :=
    softLimits_zero_of_continuous _ fun b c => continuous_const.mul (G_differentiable₁ b c).continuous
  exact absurd (h _ _ const_one_hypotheses G_hypotheses hC₁ hC₂) (by
    intro heq
    have := congrFun (congrFun (congrFun heq 2) 1) 1
    simp only [one_mul] at this
    exact G_ne_one this.symm)

#print axioms G_differentiable
#print axioms G_shadow₁
#print axioms G_principal
#print axioms norm_G_principal_le_one
#print axioms G_principal_tendsto_zero
#print axioms G_ne_one
#print axioms coefficientHypotheses_mul_G
#print axioms mul_G_ne
#print axioms not_unique_under_basic_hypotheses
#print axioms not_uniquenessUnder_basic
#print axioms soft_residue_excludes_gaussian
#print axioms soft_residue_zero_excludes_gaussian
#print axioms tendsto_sub_mul_zero
#print axioms softLimits_zero_of_continuous
#print axioms not_uniquenessUnder_softLimits_zero

end GppCelestialGaussian
