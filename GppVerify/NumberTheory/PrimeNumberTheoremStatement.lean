/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Touchstone)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# The prime number theorem, stated exactly

Physics-from-mathematics lane (Daniel, 2026-12-25): formalize number theory
from scratch, load-bearing statements first. The prime number theorem is
absent from Mathlib and from this tree as a statement. Here it is, in both
Chebyshev forms, with the equivalence of the two forms proved from
Mathlib's `|ψ x - θ x| ≤ √x log x` bound. The theorem itself is the named
open proposition `PNTTheta`; nothing here claims it.
-/

open Filter Topology Asymptotics

noncomputable section

namespace GppPNT

/-- **PNT, theta form:** `θ x / x → 1`. -/
def PNTTheta : Prop :=
  Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)

/-- **PNT, psi form:** `ψ x / x → 1`. -/
def PNTPsi : Prop :=
  Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1)

/-- The error between the two Chebyshev functions is negligible at scale
`x`: `(ψ x - θ x) / x → 0`. -/
theorem psi_sub_theta_div_tendsto_zero :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x)
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      |(Chebyshev.psi x - Chebyshev.theta x) / x| ≤
        2 * Real.sqrt x * Real.log x / x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : (0 : ℝ) < x := by linarith
    rw [abs_div, abs_of_pos hxpos]
    exact div_le_div_of_nonneg_right
      (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx) hxpos.le
  have hlim : Tendsto (fun x : ℝ => 2 * Real.sqrt x * Real.log x / x)
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      have h := Real.isLittleO_log_id_atTop
      rw [Asymptotics.isLittleO_iff_tendsto'] at h
      · simpa using h
      · filter_upwards [eventually_ne_atTop (0 : ℝ)] with x h₁ h₂ using (h₁ h₂).elim
    have hcomp := hlog.comp Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun x : ℝ => 4 * (Real.log (Real.sqrt x) / Real.sqrt x))
        atTop (𝓝 (4 * 0)) := hcomp.const_mul 4
    refine Tendsto.congr' ?_ (by simpa using h2)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqrt : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.2 hx
    have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have h := Real.log_sqrt hx.le
      linarith
    rw [hlogx]
    field_simp
    rw [Real.mul_self_sqrt hx.le]
    ring
  exact squeeze_zero_norm' hbound hlim

/-- **The two PNT forms are equivalent.** -/
theorem pntTheta_iff_pntPsi : PNTTheta ↔ PNTPsi := by
  have hdiff := psi_sub_theta_div_tendsto_zero
  constructor
  · intro h
    have : Tendsto (fun x : ℝ => Chebyshev.theta x / x +
        (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 (1 + 0)) :=
      h.add hdiff
    have h' : Tendsto (fun x : ℝ => Chebyshev.theta x / x +
        (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 1) := by
      simpa using this
    refine h'.congr (fun x => ?_)
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
      ring
  · intro h
    have : Tendsto (fun x : ℝ => Chebyshev.psi x / x -
        (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 (1 - 0)) :=
      h.sub hdiff
    have h' : Tendsto (fun x : ℝ => Chebyshev.psi x / x -
        (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 1) := by
      simpa using this
    refine h'.congr (fun x => ?_)
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
      ring

end GppPNT

end

#print axioms GppPNT.psi_sub_theta_div_tendsto_zero
#print axioms GppPNT.pntTheta_iff_pntPsi
