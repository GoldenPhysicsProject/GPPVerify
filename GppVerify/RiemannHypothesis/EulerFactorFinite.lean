/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.BoundaryCPTOrbit
import Mathlib.Tactic

/-!
# Euler factor, finite layer

`s = Δ` regardless; mechanism layer. Each prime defect
contributes the Euler factor `(1 - p^{-κ})^{-1}`, the geometric
series over defect windings `p^{-kκ}`. The finite identity is
exact: `(1 - x) * ∑_{k<N} x^k = 1 - x^N`. On the equator
`|p^{-κ}| = p^{-1/2} < 1`, so the winding series converges and
the factor is a genuine defect partition function; off the
equator the modulus moves and the `F_θ` control breaks there.
-/

noncomputable section

namespace GppEulerFactorFinite

open GppJointEigenfunction GppWittVirasoro

/-- Finite geometric identity for one Euler factor. -/
theorem euler_factor_finite (x : ℂ) (N : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range N, x ^ k = 1 - x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- Defect winding amplitude at prime `p`, winding `k`, label
`κ`: `exp(-kκ log p)`. -/
def windingAmp (p k : ℕ) (κ : ℂ) : ℂ :=
  Complex.exp (-(k : ℂ) * κ * (Real.log p : ℂ))

/-- Winding amplitudes multiply: winding `k + l` is the product
of windings `k` and `l`. Defect fusion at one prime. -/
theorem windingAmp_add (p k l : ℕ) (κ : ℂ) :
    windingAmp p (k + l) κ =
      windingAmp p k κ * windingAmp p l κ := by
  unfold windingAmp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- On the equator the single-winding modulus is `p^{-1/2}`,
strictly below one for `p ≥ 2`: the winding series converges. -/
theorem windingAmp_one_modulus_lt_one {p : ℕ} (hp : 2 ≤ p)
    (γ : ℝ) :
    ‖windingAmp p 1 (kappa γ)‖ < 1 := by
  have h : ‖windingAmp p 1 (kappa γ)‖ =
      Real.exp (-(Real.log p) / 2) := by
    unfold windingAmp
    simp only [Nat.cast_one, neg_mul, one_mul]
    convert powerSeq_eigen_modulus_equator (p := p) (by omega) γ using 2
    ring
  rw [h]
  rw [Real.exp_lt_one_iff]
  have hlog : 0 < Real.log p := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < p)
  linarith

end GppEulerFactorFinite

end

#print axioms GppEulerFactorFinite.euler_factor_finite
#print axioms GppEulerFactorFinite.windingAmp_one_modulus_lt_one
