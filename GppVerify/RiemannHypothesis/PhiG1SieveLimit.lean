/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveNorm
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Theta-kernel Euler sieve, layer 8: the Mertens product and the norm limit

`φ(P_B)/P_B = ∏_{p ≤ B}(1 − 1/p)`, and the divergence of `∑ 1/p` forces this product to tend
to `0`.  Together with the remainder bound of layer 7 this gives
`‖K_N − |g₁⟩⟨g₁|‖ → 0` as `N → ∞`.
-/

noncomputable section

namespace GppPhiG1SieveLimit

open GppPhiG1Gram GppPhiG1Operator GppPhiG1Schur GppPhiG1SieveKernel GppPhiG1SieveNorm Filter
  Topology

/-- The Mertens product `κ_B = φ(P_B)/P_B = ∏_{p ≤ B} (1 − 1/p)`. -/
theorem totient_primorial_div (B : ℕ) :
    (Nat.totient (primorial B) : ℝ) / (primorial B : ℕ) =
      ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)) := by
  have hb : (0 : ℝ) < (primorial B : ℕ) := by exact_mod_cast primorial_pos B
  have h := Nat.totient_eq_mul_prod_factors (primorial B)
  rw [primeFactors_primorial] at h
  have h' : (Nat.totient (primorial B) : ℝ) =
      (primorial B : ℕ) * ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa [one_div] using this
  rw [h']
  field_simp

/-- `κ_B ≤ exp(−∑_{p ≤ B} 1/p)`. -/
theorem kappa_le_exp (B : ℕ) :
    ∏ p ∈ Nat.primesLE B, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ Nat.primesLE B, 1 / (p : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hp'
  · have := Real.add_one_le_exp (-(1 / (p : ℝ)))
    linarith

/-- **`κ_B → 0`.** -/
theorem tendsto_kappa :
    Tendsto (fun B : ℕ => (Nat.totient (primorial B) : ℝ) / (primorial B : ℕ)) atTop (𝓝 0) := by
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
    intro n
    by_cases h : n ∈ {p : ℕ | p.Prime} <;> simp [Set.indicator, h]
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_one_div_on_primes
  have h2 : Tendsto (fun B : ℕ => ∑ p ∈ Nat.primesLE B, 1 / (p : ℝ)) atTop atTop := by
    have := h1.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun B => ?_
    simp only [Function.comp]
    rw [Finset.sum_indicator_eq_sum_filter]
    rfl
  have h3 : Tendsto (fun B : ℕ => Real.exp (-∑ p ∈ Nat.primesLE B, 1 / (p : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  refine squeeze_zero (fun B => ?_) (fun B => ?_) h3
  · rw [totient_primorial_div]
    exact Finset.prod_nonneg fun p hp => by
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hp'
  · rw [totient_primorial_div]
    exact kappa_le_exp B

/-- **The norm limit.** `‖K_N − |g₁⟩⟨g₁|‖ → 0` as `N → ∞`. -/
theorem tendsto_Ksieve_vac : Tendsto (fun N : ℕ => ‖Ksieve N - vac‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 < schurC := by
    unfold schurC
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp tendsto_kappa) (ε / schurC) (div_pos hε hC)
  refine ⟨max B (primorial B), fun N hN => ?_⟩
  have hBN : B ≤ N := le_trans (le_max_left _ _) hN
  have hbN : primorial B ≤ N := le_trans (le_max_right _ _) hN
  have hle := norm_Ksieve_sub_vac_le hBN hbN
  have hκ := hB B le_rfl
  rw [Real.dist_eq, sub_zero] at hκ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hκ0 : 0 ≤ (Nat.totient (primorial B) : ℝ) / (primorial B : ℕ) := by positivity
  rw [abs_of_nonneg hκ0, lt_div_iff₀ hC] at hκ
  exact lt_of_le_of_lt hle hκ

end GppPhiG1SieveLimit
