/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from BamBam)
-/
import GppVerify.RiemannHypothesis.PeakTailConjectureFinite
import Mathlib.Tactic

/-!
# Continuity zero conjecture, finite layer

Touchstone turn, BamBam reply, Daniel 2026-12-24:
additive C bounded on interval gives continuity at 0,
exact epsilon step. Choose n with K / (n+1) < epsilon,
eta = delta / (n+1), scaling C ((n+1) x) = (n+1) C x.
Failure log: finite window bound gives no eta, interval
bound is load-bearing. `s = Δ` regardless; finite form.
-/

noncomputable section

namespace GppContinuityZeroConjectureFinite

open GppSewingAdditivityConjectureFinite

theorem continuity_at_zero_eps {C : ℝ → ℝ} {K δ : ℝ}
    (hadd : ∀ x y : ℝ, C (x + y) = C x + C y)
    (hδ : 0 < δ)
    (hbound : ∀ x : ℝ, |x| ≤ δ → |C x| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x| < η → |C x| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (K / ε)
  refine ⟨δ / (n + 1), by positivity, ?_⟩
  intro x hx
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnx : |(n + 1 : ℝ) * x| ≤ δ := by
    rw [abs_mul, abs_of_pos hn1]
    have h := mul_lt_mul_of_pos_left hx hn1
    rw [mul_div_cancel₀ δ hn1.ne'] at h
    exact h.le
  have hb := hbound ((n + 1) * x) hnx
  have hscale : C ((n + 1 : ℝ) * x) = (n + 1) * C x := by
    have h := additive_nat_multiple hadd x (n + 1)
    push_cast at h
    push_cast
    convert h using 2 <;> ring
  rw [hscale, abs_mul, abs_of_pos hn1] at hb
  have hK : K < (n + 1) * ε := by
    have h1 : K / ε < n + 1 := by
      have hn' : K / ε < n := hn
      linarith [hn', Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_iff₀ hε] at h1
    linarith [h1]
  have : (n + 1) * |C x| < (n + 1) * ε := lt_of_le_of_lt hb hK
  exact lt_of_mul_lt_mul_left this hn1.le

end GppContinuityZeroConjectureFinite

end

#print axioms GppContinuityZeroConjectureFinite.continuity_at_zero_eps
