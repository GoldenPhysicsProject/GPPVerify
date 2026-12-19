import GppVerify.RiemannHypothesis.NymanBeurlingBoundStates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Beurling distance bound from a hypothetical off-line zero

Let `ρ` satisfy `1/2 < re ρ < 1` and `ζ ρ = 0`. This is a conditional
statement: no such zero is asserted to exist. The vector `x^{ρ-1}` is then
square-integrable on `(0, 1]`, orthogonal to every Beurling function
`beurling θ` for `0 < θ ≤ 1`, and pairs with the constant `1` to `1/ρ`.
Its squared norm is exactly `1 / (2 re ρ - 1)`.

Optimizing the Young parameter in the pairing estimate at
`δ = (2 re ρ - 1) / ‖ρ‖` gives the exact one-annihilator constant: every
finite Beurling approximant satisfies

`∫_{(0,1]} ‖1 - ∑ k, c k * beurling (θ k) x‖ ^ 2 ≥ (2 re ρ - 1) / ‖ρ‖ ^ 2`.

This is the squared modulus of the projection of `1` onto the single
annihilator direction. Equality with the distance to the full closed span
is not asserted: additional orthogonal directions may exist. A finite
numerical optimization gives an upper bound on that distance and does not
by itself prove the absence of off-line zeros. The integer-dilation family
`θ = 1 / (n + 1)` is an immediate special case.
-/

open Complex MeasureTheory Set intervalIntegral

namespace GppBeurlingDistanceBound

open GppNymanBeurling

/-- The squared norm of the bound-state vector `x^{ρ-1}` on `(0, 1]` is
exactly `1 / (2 re ρ - 1)` when `1/2 < re ρ`. -/
theorem integral_Ioc_norm_cpow_sub_one_sq {ρ : ℂ} (h : 1 / 2 < ρ.re) :
    ∫ x in Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2 = 1 / (2 * ρ.re - 1) := by
  have hpt : Set.EqOn (fun x : ℝ => ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2)
      (fun x : ℝ => x ^ (2 * ρ.re - 2)) (Ioc 0 1) := by
    intro x hx
    beta_reduce
    rw [norm_cpow_eq_rpow_re_of_pos hx.1]
    have hre : (ρ - 1).re = ρ.re - 1 := by simp
    rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hpt,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith))]
  have e : 2 * ρ.re - 2 + 1 = 2 * ρ.re - 1 := by ring
  rw [e, Real.one_rpow, Real.zero_rpow (by linarith : 2 * ρ.re - 1 ≠ 0)]
  simp

/-- **Exact finite-sum Beurling bound.** If `ζ ρ = 0` with
`1/2 < re ρ < 1`, then every finite combination of Beurling functions
misses the constant `1` by at least `(2 re ρ - 1) / ‖ρ‖ ^ 2` in squared
`L²(0, 1]` norm. -/
theorem beurling_error_sq_ge_of_offline_zero
    {ρ : ℂ} (hhalf : (1 : ℝ) / 2 < ρ.re) (hlt : ρ.re < 1)
    (hz : riemannZeta ρ = 0)
    (m : ℕ) (c : Fin m → ℂ) (θ : Fin m → ℝ)
    (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤
      ∫ x in Ioc (0 : ℝ) 1,
        ‖(1 : ℂ) - ∑ k, c k * beurling (θ k) x‖ ^ 2 := by
  have h0 : 0 < ρ.re := by linarith
  have ha : 0 < 2 * ρ.re - 1 := by linarith
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  set F : ℝ → ℂ := fun x => 1 - ∑ k, c k * beurling (θ k) x with hFdef
  set E : ℝ := ∫ x in Ioc (0 : ℝ) 1, ‖F x‖ ^ 2 with hEdef
  set B : ℝ := ∫ x in Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2 with hBdef
  have hB : B = 1 / (2 * ρ.re - 1) := integral_Ioc_norm_cpow_sub_one_sq hhalf
  set δ : ℝ := (2 * ρ.re - 1) / ‖ρ‖ with hδdef
  have hδ : 0 < δ := by positivity
  set C : ℝ := 1 + ∑ k, ‖c k‖ * (1 + θ k) with hCdef
  have hFb : ∀ x, ‖F x‖ ≤ C := by
    intro x
    calc ‖F x‖ ≤ ‖(1 : ℂ)‖ + ‖∑ k, c k * beurling (θ k) x‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k, ‖c k * beurling (θ k) x‖ := by
          rw [norm_one]; gcongr; exact norm_sum_le _ _
      _ ≤ C := by
          rw [hCdef]; gcongr with k
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_beurling_le (hθ k).1 x) (norm_nonneg _)
  have hFm : Measurable F := by
    rw [hFdef]
    exact measurable_const.sub (Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (measurable_beurling (θ k)))
  have hgi := integrableOn_cpow_sub_one h0
  have hgF : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * F x) (Ioc 0 1) :=
    Integrable.mul_bdd hgi hFm.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  have hgb : ∀ k, IntegrableOn (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * beurling (θ k) x)
      (Ioc 0 1) :=
    fun k => Integrable.mul_bdd hgi (measurable_beurling (θ k)).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_beurling_le (hθ k).1))
  have hP : ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) * F x = 1 / ρ := by
    have hpt : (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * F x) =
        fun x : ℝ => (x : ℂ) ^ (ρ - 1) -
          ∑ k, c k * ((x : ℂ) ^ (ρ - 1) * beurling (θ k) x) := by
      funext x; rw [hFdef]; simp only [mul_sub, mul_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpt, integral_sub hgi (integrable_finsetSum _ fun k _ => (hgb k).const_mul (c k)),
      integral_finsetSum _ fun k _ => (hgb k).const_mul (c k), integral_Ioc_cpow_sub_one h0]
    have hz0 : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ∫ x in Ioc (0 : ℝ) 1, c k * (((x : ℝ) : ℂ) ^ (ρ - 1) * beurling (θ k) x) = 0 := by
      intro k _
      rw [MeasureTheory.integral_const_mul, beurling_orthogonal (hθ k).1 (hθ k).2 h0 hlt hz, mul_zero]
    rw [Finset.sum_eq_zero hz0, sub_zero]
  have hF2 : IntegrableOn (fun x : ℝ => ‖F x‖ ^ 2) (Ioc 0 1) :=
    IntegrableOn.of_bound measure_Ioc_lt_top (hFm.norm.pow_const 2).aestronglyMeasurable
      (C ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFb x) 2)
  have hg2 := integrableOn_norm_cpow_sq hhalf
  have hbound : ‖∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) * F x‖ ≤
      (δ⁻¹ * E) / 2 + δ * B / 2 := by
    calc ‖∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1) * F x‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (ρ - 1) * F x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc (0 : ℝ) 1,
            (δ⁻¹ * ‖F x‖ ^ 2 + δ * ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2) / 2 := by
          refine setIntegral_mono_on hgF.norm
            (((hF2.const_mul δ⁻¹).add (hg2.const_mul δ)).div_const 2) measurableSet_Ioc
            (fun x _ => ?_)
          rw [norm_mul]
          have key : 0 ≤ (‖F x‖ - δ * ‖(x : ℂ) ^ (ρ - 1)‖) ^ 2 := sq_nonneg _
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have hkey : ‖(x : ℂ) ^ (ρ - 1)‖ * ‖F x‖ * 2 ≤
              δ⁻¹ * ‖F x‖ ^ 2 + δ * ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2 := by
            have hd : δ * (δ⁻¹ * ‖F x‖ ^ 2 + δ * ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2) =
                ‖F x‖ ^ 2 + δ ^ 2 * ‖(x : ℂ) ^ (ρ - 1)‖ ^ 2 := by field_simp
            nlinarith [key, hd, mul_pos hδ hδ]
          linarith
      _ = (δ⁻¹ * E) / 2 + δ * B / 2 := by
          rw [hEdef, hBdef, MeasureTheory.integral_div,
            integral_add (hF2.const_mul δ⁻¹) (hg2.const_mul δ), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          ring
  rw [hP, norm_div, norm_one] at hbound
  have hδB : δ * B = 1 / ‖ρ‖ := by
    rw [hδdef, hB]; field_simp
  have hδinv : δ⁻¹ = ‖ρ‖ / (2 * ρ.re - 1) := by
    rw [hδdef, inv_div]
  rw [hδB, hδinv] at hbound
  have hrw : ‖ρ‖ / (2 * ρ.re - 1) * E = ‖ρ‖ * E / (2 * ρ.re - 1) := by ring
  have h3 : 1 / ‖ρ‖ ≤ ‖ρ‖ * E / (2 * ρ.re - 1) := by linarith
  have h4 : 2 * ρ.re - 1 ≤ E * ‖ρ‖ ^ 2 := by
    have h5 := (div_le_div_iff₀ hr ha).mp h3
    nlinarith [h5]
  rw [hEdef] at h4 ⊢
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < ‖ρ‖ ^ 2)).2 h4

/-- **Integer-dilation form.** The same exact bound for the Beurling
family `θ = 1 / (n + 1)`, `n : ℕ`. -/
theorem beurling_error_sq_ge_of_offline_zero_int
    {ρ : ℂ} (hhalf : (1 : ℝ) / 2 < ρ.re) (hlt : ρ.re < 1)
    (hz : riemannZeta ρ = 0)
    (m : ℕ) (c : Fin m → ℂ) (n : Fin m → ℕ) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤
      ∫ x in Ioc (0 : ℝ) 1,
        ‖(1 : ℂ) - ∑ k, c k * beurling (1 / ((n k : ℝ) + 1)) x‖ ^ 2 :=
  beurling_error_sq_ge_of_offline_zero hhalf hlt hz m c
    (fun k => 1 / ((n k : ℝ) + 1))
    (fun k => ⟨by positivity, by
      rw [div_le_one (by positivity : (0 : ℝ) < (n k : ℝ) + 1)]
      have : (0 : ℝ) ≤ n k := by exact_mod_cast Nat.zero_le _
      linarith⟩)

#print axioms integral_Ioc_norm_cpow_sub_one_sq
#print axioms beurling_error_sq_ge_of_offline_zero
#print axioms beurling_error_sq_ge_of_offline_zero_int

end GppBeurlingDistanceBound
