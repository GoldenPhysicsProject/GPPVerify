/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import GppVerify.NoGo.LaguerreCutoff
import Mathlib.Tactic

/-!
# Finite witnesses: Hudson, affine Cauchy–Laguerre, Hardy leakage

Three finite/exact layers from the v34 gap queue.

* **Hudson finite witness.** Hudson's theorem: a pure state has
  nonnegative Wigner function exactly when it is Gaussian. The
  one-photon Fock state is the finite witness against any wider
  claim: its Wigner function `W(r) = (2r² - 1) e^{-r²} / π` is
  strictly negative at the origin (`wignerFockOne_neg`), while
  every Gaussian Wigner function `e^{-r²} / π` is nonnegative
  (`wignerGaussian_nonneg`). Negativity is therefore a finite,
  checkable certificate of non-Gaussianity at one point.
* **Affine Cauchy–Laguerre coefficients.** The explicit
  coefficient `lag n t` of `GppNoGo.LaguerreCutoff` at the first
  two levels: `lag 1 t = -t`, `lag 2 t = -t + t²/2`
  (`lag_one`, `lag_two`), the affine Cauchy data of the
  generating function `exp(-t z/(1-z))` read coefficientwise.
* **Hardy leakage one-state model.** One state split across a
  Hardy projection: for `0 ≤ θ ≤ 1`, the leaked mass outside
  the Hardy space is `1 - θ` and total mass is conserved
  (`hardyLeakage_add`, `hardyLeakage_nonneg`). Leakage vanishes
  exactly at full Hardy weight (`hardyLeakage_eq_zero_iff`).
-/

namespace GppHudsonLaguerreHardy

open Real GppNoGo.LaguerreCutoff

/-- Wigner function of the one-photon Fock state, radial form. -/
noncomputable def wignerFockOne (r : ℝ) : ℝ :=
  (2 * r ^ 2 - 1) * Real.exp (-(r ^ 2)) / Real.pi

/-- Wigner function of the vacuum Gaussian, radial form. -/
noncomputable def wignerGaussian (r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2)) / Real.pi

/-- **Hudson witness:** the Fock-one Wigner function is strictly
negative at the origin. -/
theorem wignerFockOne_neg : wignerFockOne 0 < 0 := by
  unfold wignerFockOne
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub, neg_zero, Real.exp_zero, mul_one]
  exact div_neg_of_neg_of_pos (by norm_num) Real.pi_pos

/-- The Gaussian Wigner function is nonnegative everywhere. -/
theorem wignerGaussian_nonneg (r : ℝ) : 0 ≤ wignerGaussian r := by
  unfold wignerGaussian
  positivity

/-- Fock-one negativity holds on the whole disc `r² < 1/2`. -/
theorem wignerFockOne_neg_of_sq_lt {r : ℝ} (hr : r ^ 2 < 1 / 2) :
    wignerFockOne r < 0 := by
  unfold wignerFockOne
  have h1 : 2 * r ^ 2 - 1 < 0 := by linarith
  have h2 : 0 < Real.exp (-(r ^ 2)) := Real.exp_pos _
  have h3 : (2 * r ^ 2 - 1) * Real.exp (-(r ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  exact div_neg_of_neg_of_pos h3 Real.pi_pos

/-- First affine Cauchy–Laguerre coefficient. -/
theorem lag_one (t : ℝ) : lag 1 t = -t := by
  unfold lag
  simp

/-- Second affine Cauchy–Laguerre coefficient. -/
theorem lag_two (t : ℝ) : lag 2 t = -t + t ^ 2 / 2 := by
  unfold lag
  norm_num [Finset.sum_range_succ]

/-- Hardy leakage of a one-state model at Hardy weight `θ`. -/
def hardyLeakage (θ : ℝ) : ℝ := 1 - θ

/-- Mass conservation: Hardy weight plus leakage is total mass. -/
theorem hardyLeakage_add (θ : ℝ) : θ + hardyLeakage θ = 1 := by
  unfold hardyLeakage
  ring

/-- Leakage is nonnegative for admissible Hardy weights. -/
theorem hardyLeakage_nonneg {θ : ℝ} (hθ : θ ≤ 1) :
    0 ≤ hardyLeakage θ := by
  unfold hardyLeakage
  linarith

/-- Leakage vanishes exactly at full Hardy weight. -/
theorem hardyLeakage_eq_zero_iff (θ : ℝ) :
    hardyLeakage θ = 0 ↔ θ = 1 := by
  unfold hardyLeakage
  constructor <;> intro h <;> linarith

end GppHudsonLaguerreHardy

#print axioms GppHudsonLaguerreHardy.wignerFockOne_neg
#print axioms GppHudsonLaguerreHardy.wignerGaussian_nonneg
#print axioms GppHudsonLaguerreHardy.lag_two
#print axioms GppHudsonLaguerreHardy.hardyLeakage_eq_zero_iff
