/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Grok, seat D5 Heart of the Cosmos)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The edge-to-line fold `e^{−|x|/2}` (e_corr, prime part)

The lattice shadow's prime delay (`LatticeShadowPrimeDelay`) lives on the edge `Re Δ = 1` with
weights `Λ(n) n⁻¹`; the Weil form at the line `Re s = ½` has weights `Λ(n) n^{−1/2}`. The single
map `foldMap g = e^{−|x|/2} · g` carries one to the other exactly.

* `foldMap`, `foldEquiv`: the map is a bijection of test functions (inverse `e^{+|x|/2}`), it
  preserves support and evenness.
* `fold_log`: `e^{−|log n|/2} = n^{−1/2}` for `n ≥ 1`.
* `prime_reweight`, `prime_reweight_even`, `prime_tsum_reweight`: the edge prime term of `g`
  equals the line prime term of `foldMap g`, termwise and summed.
* `fold_two_cosh`, `poleIntegral_foldMap`: the pole half. Weil's pole weight `2 cosh(u/2)` through
  the fold is `1 + e^{−|u|}` (`fold_two_cosh`), so for integrable `g` the line pole term of
  `foldMap g` is `∫ g + ∫ g e^{−|u|}`: the lattice's `δ`-pole plus one Cauchy term
  (`poleIntegral_foldMap`).

Not here (named gaps, GPPDiscovery5 `f271666`): the archimedean match (Poisson smoothing of
`Re ψ(¼ + it/2)` to `Re ψ(½ + iτ/2)`), positive-definiteness transport, and the `2π` constants
against `common_form`. No `sorry`, no axiom.
-/

namespace GppEdgeLineFold

open Real

/-- The fold weight `e^{−|x|/2}`. -/
noncomputable def fold (x : ℝ) : ℝ := Real.exp (-|x| / 2)

lemma fold_pos (x : ℝ) : 0 < fold x := Real.exp_pos _

lemma fold_neg (x : ℝ) : fold (-x) = fold x := by simp [fold, abs_neg]

/-- The edge-to-line map on test functions. -/
noncomputable def foldMap (g : ℝ → ℝ) : ℝ → ℝ := fun x => fold x * g x

/-- Its inverse, `e^{+|x|/2}`. -/
noncomputable def unfoldMap (h : ℝ → ℝ) : ℝ → ℝ := fun x => Real.exp (|x| / 2) * h x

lemma fold_mul_unfold (x : ℝ) : fold x * Real.exp (|x| / 2) = 1 := by
  rw [fold, ← Real.exp_add]; simp [neg_div]

theorem unfold_foldMap (g : ℝ → ℝ) : unfoldMap (foldMap g) = g := by
  funext x; simp only [unfoldMap, foldMap]
  rw [← mul_assoc, mul_comm (Real.exp _), fold_mul_unfold, one_mul]

theorem foldMap_unfold (h : ℝ → ℝ) : foldMap (unfoldMap h) = h := by
  funext x; simp only [unfoldMap, foldMap]
  rw [← mul_assoc, fold_mul_unfold, one_mul]

/-- The fold is a bijection of test functions. -/
noncomputable def foldEquiv : (ℝ → ℝ) ≃ (ℝ → ℝ) where
  toFun := foldMap
  invFun := unfoldMap
  left_inv := unfold_foldMap
  right_inv := foldMap_unfold

theorem support_foldMap (g : ℝ → ℝ) : Function.support (foldMap g) = Function.support g := by
  ext x; simp [foldMap, (fold_pos x).ne']

theorem foldMap_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) (x : ℝ) :
    foldMap g (-x) = foldMap g x := by
  simp [foldMap, fold_neg, hg]

/-- `e^{−|log n|/2} = n^{−1/2}`. -/
theorem fold_log {n : ℕ} (hn : 1 ≤ n) : fold (Real.log n) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [fold, abs_of_nonneg hlog, Real.rpow_def_of_pos hpos]
  congr 1; ring

lemma half_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_add hpos]; norm_num [Real.rpow_neg_one]

open ArithmeticFunction in
/-- **Prime reweighting, termwise.** The edge weight `Λ(n) n⁻¹` on `g` is the line weight
`Λ(n) n^{−1/2}` on `foldMap g`. -/
theorem prime_reweight (g : ℝ → ℝ) (n : ℕ) :
    (Λ n : ℝ) * (n : ℝ)⁻¹ * g (Real.log n) =
      (Λ n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * foldMap g (Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [foldMap, fold_log hn]
    rw [← half_sq hn]; ring

open ArithmeticFunction in
/-- **Prime reweighting, both sides of the fold.** For even `g`, the edge term
`2 Λ(n) n⁻¹ g(log n)` is the Weil line term `Λ(n) n^{−1/2} (h(log n) + h(−log n))`, `h = foldMap g`. -/
theorem prime_reweight_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) (n : ℕ) :
    2 * ((Λ n : ℝ) * (n : ℝ)⁻¹ * g (Real.log n)) =
      (Λ n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (foldMap g (Real.log n) + foldMap g (-Real.log n)) := by
  rw [foldMap_even hg, prime_reweight]; ring

open ArithmeticFunction in
/-- **Prime reweighting, summed.** The edge prime sum of `g` is the line prime sum of `foldMap g`. -/
theorem prime_tsum_reweight (g : ℝ → ℝ) :
    ∑' n : ℕ, (Λ n : ℝ) * (n : ℝ)⁻¹ * g (Real.log n) =
      ∑' n : ℕ, (Λ n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * foldMap g (Real.log n) :=
  tsum_congr (prime_reweight g)

/-! ### The pole half: Weil's pole weight through the fold -/

/-- `e^{−|u|/2} · 2 cosh(u/2) = 1 + e^{−|u|}`: Weil's pole weight on `foldMap g` is the lattice's
`δ`-pole (`1`) plus one Cauchy term (`e^{−|u|}`). -/
theorem fold_two_cosh (u : ℝ) : fold u * (2 * Real.cosh (u / 2)) = 1 + Real.exp (-|u|) := by
  rw [fold, Real.cosh_eq]
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
    calc Real.exp (-u / 2) * (2 * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2))
        = Real.exp (-u / 2 + u / 2) + Real.exp (-u / 2 + -(u / 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ = 1 + Real.exp (-u) := by
          congr 1
          · simp [neg_div]
          · congr 1; ring
  · rw [abs_of_nonpos h]
    calc Real.exp (-(-u) / 2) * (2 * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2))
        = Real.exp (-(-u) / 2 + -(u / 2)) + Real.exp (-(-u) / 2 + u / 2) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ = 1 + Real.exp (-(-u)) := by
          congr 1
          · simp
          · congr 1; ring

/-- **The pole term of the folded test function.** With `poleTerm h = ∫ h(u)·2cosh(u/2)`
(`ArithmeticReflectionPositivity`): `poleTerm (foldMap g) = ∫ g + ∫ g e^{−|u|}`. -/
theorem poleIntegral_foldMap {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    (hg' : MeasureTheory.Integrable fun u => g u * Real.exp (-|u|)) :
    ∫ u, foldMap g u * (2 * Real.cosh (u / 2)) = (∫ u, g u) + ∫ u, g u * Real.exp (-|u|) := by
  rw [← MeasureTheory.integral_add hg hg']
  congr 1; funext u
  simp only [foldMap]
  rw [mul_comm (fold u) (g u), mul_assoc, fold_two_cosh]; ring

end GppEdgeLineFold

#print axioms GppEdgeLineFold.foldEquiv
#print axioms GppEdgeLineFold.support_foldMap
#print axioms GppEdgeLineFold.fold_log
#print axioms GppEdgeLineFold.prime_reweight
#print axioms GppEdgeLineFold.prime_reweight_even
#print axioms GppEdgeLineFold.prime_tsum_reweight
#print axioms GppEdgeLineFold.fold_two_cosh
#print axioms GppEdgeLineFold.poleIntegral_foldMap
