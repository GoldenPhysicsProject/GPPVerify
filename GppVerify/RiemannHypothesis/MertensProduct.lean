/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveLimit
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial

/-!
# The Mertens product: a `1 / log` bound by the Euler product against the harmonic sum

For `B ≥ 1`,
`∏_{p ≤ B} (1 − 1/p) ≤ 1 / log (B + 1)`.

Every `n ≤ B` is `(B+1)`-smooth, so the harmonic sum `∑_{n ≤ B} 1/n` is bounded by the sum of `1/m`
over all `(B+1)`-smooth `m`, and the Euler product (Mathlib's `EulerProduct`, geometric form) says
that sum equals `∏_{p ≤ B} (1 − 1/p)⁻¹`. With `log (B + 1) ≤ ∑_{n ≤ B} 1/n` this is the bound.

The explicit constant is `c₀ = 1`. This is the elementary Euler-product bound; Mertens' asymptotic
`∏_{p ≤ B} (1 − 1/p) ~ e^{-γ} / log B` is sharper and is not used.
-/

noncomputable section

namespace GppMertensProduct

open Finset

/-- The completely multiplicative function `n ↦ n⁻¹`. -/
def invHom : ℕ →* ℝ where
  toFun n := ((n : ℕ) : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

theorem norm_invHom_lt_one {p : ℕ} (hp : p.Prime) : ‖invHom p‖ < 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  show ‖((p : ℕ) : ℝ)⁻¹‖ < 1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp0.le)]
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- **Euler product against the harmonic sum.** `∑_{n ≤ B} 1/n ≤ ∏_{p ≤ B} (1 − 1/p)⁻¹`. -/
theorem harmonic_le_prod (B : ℕ) :
    ∑ n ∈ Finset.Icc 1 B, ((n : ℕ) : ℝ)⁻¹ ≤ ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  obtain ⟨_, hs⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invHom) (fun {p} hp => norm_invHom_lt_one hp) (B + 1)
  have hmem : ∀ n ∈ Finset.Icc 1 B, n ∈ (B + 1).smoothNumbers := fun n hn => by
    rw [Finset.mem_Icc] at hn
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  have key := sum_le_hasSum ((Finset.Icc 1 B).subtype (fun n => n ∈ (B + 1).smoothNumbers))
    (fun m _ => by
      show 0 ≤ ((m : ℕ) : ℝ)⁻¹
      exact inv_nonneg.mpr (Nat.cast_nonneg _)) hs
  rw [Finset.sum_subtype_of_mem (fun n => invHom n) hmem] at key
  have e : ∏ p ∈ (B + 1).primesBelow, (1 - invHom p)⁻¹ =
      ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))⁻¹ := by
    show ∏ p ∈ Nat.primesLE B, (1 - invHom p)⁻¹ = _
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [invHom, one_div]
  rw [e] at key
  simpa [invHom] using key

/-- **The Mertens product bound.** For `B ≥ 1`: `∏_{p ≤ B} (1 − 1/p) ≤ 1 / log (B + 1)`. -/
theorem prod_le_inv_log {B : ℕ} (hB : 1 ≤ B) :
    ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log ((B : ℝ) + 1) := by
  have hL : 0 < Real.log ((B : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith)
  have hfac : ∀ p ∈ Nat.primesLE B, 0 < 1 - 1 / (p : ℝ) := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hP : 0 < ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)) := Finset.prod_pos hfac
  have hlog : Real.log ((B : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 B, ((n : ℕ) : ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic B
    have h2 : ((harmonic B : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 B, ((n : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [h2] at h
    simpa using h
  have hprod : ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))⁻¹ =
      (∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)))⁻¹ := Finset.prod_inv_distrib _
  have h1 := hlog.trans (harmonic_le_prod B)
  rw [hprod] at h1
  rw [le_div_iff₀ hL]
  calc (∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))) * Real.log ((B : ℝ) + 1)
      ≤ (∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left h1 hP.le
    _ = 1 := mul_inv_cancel₀ hP.ne'

end GppMertensProduct
