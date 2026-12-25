/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.ChebyshevGrowthConjectureFinite
import Mathlib.Tactic

/-!
# Growth assembly conjecture, finite layer

Touchstone AntitoneOn assembled, BamBam growth,
Daniel 2026-12-24: centre cutoff D over primes <= N
at least theta N / sqrt N termwise, log p / sqrt p
>= log p / sqrt N. With Chebyshev theta_ge growth
c sqrt N vehicle complete. Failure log: rpow sqrt
conversion friction point. `s = Δ` regardless.
-/

noncomputable section

namespace GppGrowthAssemblyConjectureFinite

open GppRenormalizedDifferenceConjectureFinite

theorem cutoffSum_ge_theta_div_sqrt (N : ℕ) :
    Chebyshev.theta N / Real.sqrt N
      ≤ cutoffSum (Nat.primesLE N) (1 / 2) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_div]
  unfold cutoffSum
  apply Finset.sum_le_sum
  intro p hp
  rw [Nat.mem_primesLE] at hp
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast hp.1
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hsqrt : Real.sqrt p ≤ Real.sqrt N := Real.sqrt_le_sqrt hpN
  have hrpow : (p : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt p := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ p),
      ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow]
  by_cases hp0 : p = 0
  · subst hp0
    norm_num at hp
  have hsp : 0 < Real.sqrt p :=
    Real.sqrt_pos.mpr (by exact_mod_cast hp.2.pos)
  have hsN : 0 < Real.sqrt N :=
    lt_of_lt_of_le hsp hsqrt
  rw [div_le_iff₀ hsN]
  have h1 : Real.log p / Real.sqrt p * Real.sqrt N
      = Real.log p * (Real.sqrt N / Real.sqrt p) := by ring
  rw [mul_one_div, h1]
  apply le_mul_of_one_le_right hlog
  rw [le_div_iff₀ hsp]
  simpa using hsqrt

end GppGrowthAssemblyConjectureFinite

end

#print axioms GppGrowthAssemblyConjectureFinite.cutoffSum_ge_theta_div_sqrt
