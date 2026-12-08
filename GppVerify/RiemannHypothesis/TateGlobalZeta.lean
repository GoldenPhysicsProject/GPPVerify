/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.MeyerAveraging
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Tate global zeta integral for `ℚ`, unfolded: the Mellin transform of Meyer's averaging map

`tateZeta f s = ∫_0^∞ E f(x) x^{s-1} dx`, where `E f(x) = Σ_{q ≠ 0} f((x, 1) q)` is the averaging map of
`MeyerAveraging`. This is the global zeta integral `∫_{𝔸^× / ℚ^×}`-unfolded over `ℝ₊`; the unfolding
to an integral over the idele group is a separate theorem.

* `mellinConvergent_schwartz`: a Schwartz function has a convergent Mellin transform for `Re s > 0`.
* `integral_norm_scaled`: the modulus of the dilated Mellin integrand scales by `a^{-σ}`.
* `mellin_tsum_succ_mul`: for `Re s > 1`, `∫_0^∞ (Σ_{n ≥ 1} φ(n x)) x^{s-1} dx = ζ(s) ∫_0^∞ φ(x) x^{s-1} dx`
  (interchange of sum and integral, `integral_tsum_of_summable_integral_norm`).
* `tsum_int_even`: the sum over `ℤ` of an even summable function is `ψ(0) + 2 Σ_{n ≥ 1} ψ(n)`.
* `meyerReal`, `tateZeta`: the averaging map on `ℝ` and its Mellin transform.
* `meyerReal_pureTensor_even`: for even Schwartz `φ` and `x > 0`, `E(φ ⊗ 1_{∏ℤ_v})(x) = 2 Σ_{n ≥ 1} φ(n x)`.
* **`tateZeta_pureTensor_even`**: for even Schwartz `φ` and `Re s > 1`,
  `Z(φ ⊗ 1_{∏ℤ_v}, s) = 2 ζ(s) · ∫_0^∞ φ(x) x^{s-1} dx`.

For the Gaussian `φ(x) = e^{-π x²}` the Mellin factor is `½ π^{-s/2} Γ(s/2)`, which gives
`Z = π^{-s/2} Γ(s/2) ζ(s)`, the completed zeta function; that identification needs the Gaussian as a
Schwartz function, which is a separate module. No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Asymptotics Topology Complex GppIdeleQ GlobalTate.Poisson GlobalTate.Meyer
open scoped SchwartzMap

namespace GlobalTate.Zeta

/-- A Schwartz function is bounded. -/
theorem schwartz_bound (φ : 𝓢(ℝ, ℂ)) : ∃ C : ℝ, ∀ x : ℝ, ‖φ x‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := φ.decay 0 0
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_zero] using hC x⟩

/-- A Schwartz function has a convergent Mellin transform on `Re s > 0`. -/
theorem mellinConvergent_schwartz (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => φ x) s := by
  refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) ?_ ?_ (by linarith) ?_ hs
  · exact φ.continuous.locallyIntegrable.locallyIntegrableOn _
  · have h := (φ.isBigO_cocompact_rpow (-(s.re + 1))).mono (atTop_le_cocompact (α := ℝ))
    exact h.congr' EventuallyEq.rfl
      (eventually_atTop.2 ⟨0, fun x hx => by simp [Real.norm_of_nonneg hx]⟩)
  · obtain ⟨C, hC⟩ := schwartz_bound φ
    refine IsBigO.of_bound C (Eventually.of_forall fun x => ?_)
    simpa using hC x


/-- Pointwise: the modulus of the Mellin integrand at `x > 0`. -/
lemma norm_mellin_integrand (s : ℂ) {x : ℝ} (hx : 0 < x) (y : ℂ) :
    ‖(x : ℂ) ^ (s - 1) • y‖ = x ^ (s.re - 1) * ‖y‖ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- The modulus of the scaled Mellin integrand scales by `a ^ (-σ)`. -/
theorem integral_norm_scaled (φ : 𝓢(ℝ, ℂ)) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((σ : ℂ) - 1) • φ (x * a)‖ =
      a ^ (-σ) * ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((σ : ℂ) - 1) • φ x‖ := by
  set G : ℝ → ℝ := fun y => ‖(y : ℂ) ^ ((σ : ℂ) - 1) • φ y‖ with hG
  have h1 : ∀ x ∈ Ioi (0 : ℝ),
      ‖(x : ℂ) ^ ((σ : ℂ) - 1) • φ (x * a)‖ = a ^ (1 - σ) * G (a * x) := by
    intro x hx
    have hx' : 0 < x := hx
    have hax : 0 < a * x := mul_pos ha hx'
    simp only [hG]
    rw [norm_mellin_integrand _ hx', norm_mellin_integrand _ hax, mul_comm x a]
    simp only [Complex.ofReal_re]
    rw [Real.mul_rpow ha.le hx'.le, show (σ - 1) = -(1 - σ) by ring, Real.rpow_neg ha.le]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 ha, mul_zero]
  simp only [smul_eq_mul]
  rw [Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]
  have : a ^ σ ≠ 0 := (Real.rpow_pos_of_pos ha σ).ne'
  field_simp


/-- **Mellin transform of a dilation orbit sum.** For `Re s > 1`,
`∫_0^∞ (Σ_{n ≥ 1} φ(n x)) x^{s-1} dx = ζ(s) · ∫_0^∞ φ(x) x^{s-1} dx`. -/
theorem mellin_tsum_succ_mul (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x : ℝ => ∑' n : ℕ, φ (x * ((n : ℝ) + 1))) s =
      riemannZeta s * mellin (fun x : ℝ => φ x) s := by
  have hs0 : 0 < s.re := by linarith
  have ha : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  set g : ℕ → ℝ → ℂ := fun n x => (x : ℂ) ^ (s - 1) • φ (x * ((n : ℝ) + 1)) with hg
  have hmc : ∀ n : ℕ, MellinConvergent (fun t : ℝ => φ (t * ((n : ℝ) + 1))) s := fun n => by
    simp_rw [mul_comm _ ((n : ℝ) + 1)]
    exact (MellinConvergent.comp_mul_left (ha n)).2 (mellinConvergent_schwartz φ hs0)
  have hint : ∀ n : ℕ, Integrable (g n) (volume.restrict (Ioi (0 : ℝ))) := fun n => hmc n
  set C : ℝ := ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (((s.re : ℝ) : ℂ) - 1) • φ x‖ with hC
  have hnormeq : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖g n x‖ = ((n : ℝ) + 1) ^ (-s.re) * C := by
    intro n
    rw [← integral_norm_scaled φ s.re (ha n)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : 0 < x := hx
    simp only [hg]
    rw [norm_mellin_integrand _ hx', norm_mellin_integrand _ hx']
    simp
  have hnorm : Summable fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖g n x‖ := by
    simp_rw [hnormeq]
    have h1 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) :=
      Real.summable_nat_rpow.2 (by linarith)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-s.re)) :=
      (summable_nat_add_iff 1).2 h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_right C
  have hsum := integral_tsum_of_summable_integral_norm hint hnorm
  unfold mellin
  have hpt : ∀ x : ℝ, (x : ℂ) ^ (s - 1) • ∑' n : ℕ, φ (x * ((n : ℝ) + 1)) = ∑' n : ℕ, g n x := by
    intro x
    simp only [hg, smul_eq_mul]
    exact (tsum_mul_left).symm
  simp_rw [hpt]
  rw [← hsum]
  have hn : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), g n x = (((n : ℂ) + 1) ^ (-s)) * mellin (fun x : ℝ => φ x) s := by
    intro n
    have := mellin_comp_mul_right (fun x : ℝ => φ x) s (ha n)
    unfold mellin at this
    simp only [hg]
    rw [show (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • φ (x * ((n : ℝ) + 1))) = _ from this]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, smul_eq_mul, mellin]
  simp_rw [hn]
  rw [tsum_mul_right, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  refine tsum_congr fun n => ?_
  rw [one_div, Complex.cpow_neg]


/-- The sum over `ℤ` of an even summable function. -/
theorem tsum_int_even (ψ : ℤ → ℂ) (hs : Summable ψ) (he : ∀ n, ψ (-n) = ψ n) :
    ∑' n : ℤ, ψ n = ψ 0 + 2 * ∑' n : ℕ, ψ ((n : ℤ) + 1) := by
  have h1 : Summable fun n : ℕ => ψ n := hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => ψ (-((n : ℤ) + 1)) :=
    hs.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  have h3 : ∀ n : ℕ, ψ (-((n : ℤ) + 1)) = ψ ((n : ℤ) + 1) := fun n => he _
  simp_rw [h3]
  rw [h1.tsum_eq_zero_add]
  simp
  ring

/-- Meyer's averaging map on the real line: `x ↦ Σ_{q ≠ 0} f((x, 1) q)`. -/
noncomputable def meyerReal (f : AQ → ℂ) (x : ℝ) : ℂ :=
  ∑' q : ℚ, f (((x : ℝ), (1 : Af)) * principal q) - f 0

theorem meyerReal_eq (f : AQ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    meyerReal f x = meyerAvgIdele f (realIdele x hx) := by
  unfold meyerReal meyerAvgIdele
  rw [ideleToAdele_realIdele]

/-- **The Tate global zeta integral for `ℚ`, in unfolded (Meyer) form:** the Mellin transform on
`ℝ₊` of the averaging map, `Z(f, s) = ∫_0^∞ E f(x) x^{s-1} dx`. -/
noncomputable def tateZeta (f : AQ → ℂ) (s : ℂ) : ℂ := mellin (meyerReal f) s

/-- For an even Schwartz function and `x > 0`, the averaging map of `φ ⊗ 1_{∏ℤ_v}` is
`2 Σ_{n ≥ 1} φ(n x)`. -/
theorem meyerReal_pureTensor_even (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ (-x) = φ x) {x : ℝ} (hx : 0 < x) :
    meyerReal (pureTensor φ intIndicator) x = 2 * ∑' n : ℕ, φ (x * ((n : ℝ) + 1)) := by
  rw [meyerReal_eq _ hx.ne', meyerAvg_pureTensor]
  have hsum : Summable (fun n : ℤ => φ (x * n)) := by
    have := summable_schwartz_int (SchwartzMap.affineComp φ x hx.ne' 0)
    simpa [SchwartzMap.affineComp_apply] using this
  have := tsum_int_even (fun n : ℤ => φ (x * n)) hsum (fun n => by simp [hφ])
  rw [this]
  simp

/-- **Stage B.** For `φ` an even Schwartz function and `Re s > 1`,
`Z(φ ⊗ 1_{∏ℤ_v}, s) = 2 ζ(s) · ∫_0^∞ φ(x) x^{s-1} dx`. -/
theorem tateZeta_pureTensor_even (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ (-x) = φ x) {s : ℂ} (hs : 1 < s.re) :
    tateZeta (pureTensor φ intIndicator) s = 2 * riemannZeta s * mellin (fun x : ℝ => φ x) s := by
  unfold tateZeta mellin
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • meyerReal (pureTensor φ intIndicator) x =
      (2 : ℂ) • ((x : ℂ) ^ (s - 1) • ∑' n : ℕ, φ (x * ((n : ℝ) + 1))) := by
    intro x hx
    rw [meyerReal_pureTensor_even φ hφ hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul]
  have := mellin_tsum_succ_mul φ hs
  unfold mellin at this
  rw [this]
  simp [smul_eq_mul, mul_assoc]

end GlobalTate.Zeta

#print axioms GlobalTate.Zeta.mellinConvergent_schwartz
#print axioms GlobalTate.Zeta.integral_norm_scaled
#print axioms GlobalTate.Zeta.mellin_tsum_succ_mul
#print axioms GlobalTate.Zeta.tsum_int_even
#print axioms GlobalTate.Zeta.meyerReal_eq
#print axioms GlobalTate.Zeta.meyerReal_pureTensor_even
#print axioms GlobalTate.Zeta.tateZeta_pureTensor_even
