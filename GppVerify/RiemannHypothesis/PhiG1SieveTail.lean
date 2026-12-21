/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1SieveRow
import GppVerify.RiemannHypothesis.PhiG1SieveOrder

/-!
# Theta-kernel Euler sieve, layer 6: finite Schur bound on a coprime tail

For `b ≥ 1` and a finite `S ⊆ ℕ₊` of indices `n > b` coprime to `b`,
`‖∑_{n∈S} c_n g_n‖² ≤ (φ(b)/b) · C · ∑_{n∈S} |c_n|²`
with the exact Schur constant `C`, and consequently the Bessel-type inequality
`∑_{n∈S} |⟪g_n, x⟫|² ≤ (φ(b)/b) · C · ‖x‖²`.
-/

noncomputable section

namespace GppPhiG1SieveTail

open GppPhiG1Gram GppPhiG1Schur GppPhiG1SchurFinite GppPhiG1Norm GppPhiG1Operator
  GppPhiG1SieveRow MeasureTheory

/-- The tail condition on an index: `n > b` and `gcd(b, n) = 1`. -/
def Tail (b : ℕ) (n : ℕ+) : Prop := b < (n : ℕ) ∧ Nat.Coprime b (n : ℕ)

/-- Row sums over a finite coprime tail of `ℕ₊`. -/
theorem row_sum_tail {b : ℕ} (hb : 0 < b) (S : Finset ℕ+) (hS : ∀ n ∈ S, Tail b n) (m : ℕ+) :
    ∑ n ∈ S, Gk m n * wt n ≤ (((Nat.totient b : ℝ) / b) * schurC) * wt m := by
  classical
  have hm : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have h := row_sum_coprime_le hm hb (S.image (fun n : ℕ+ => (n : ℕ))) (by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact hS k hk)
  rw [Finset.sum_image (fun a _ b _ h => PNat.coe_injective h)] at h
  have e : ((Nat.totient b : ℝ) / b) * (schurC * ((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
      (((Nat.totient b : ℝ) / b) * schurC) * wt m := by
    simp only [wt]; ring
  rw [← e]
  exact h

/-- **Finite norm bound on a coprime tail.** -/
theorem norm_sq_sum_tail_le {b : ℕ} (hb : 0 < b) (S : Finset ℕ+) (hS : ∀ n ∈ S, Tail b n)
    (c : ℕ+ → ℂ) :
    ‖∑ n ∈ S, c n • gL n‖ ^ 2 ≤ (((Nat.totient b : ℝ) / b) * schurC) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  set v : H := ∑ n ∈ S, c n • gL n with hv
  have hinner : inner ℂ v v = ∑ m ∈ S, ∑ n ∈ S,
      (starRingEnd ℂ) (c m) * c n * ((Gk m n : ℝ) : ℂ) := by
    rw [hv, sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_gL]
    simp only [Gk, gram]
    ring
  have h1 : ‖v‖ ^ 2 ≤ ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * Gk m n := by
    have e : ((‖v‖ : ℝ) : ℂ) ^ 2 = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
    have h2 : ‖v‖ ^ 2 = ‖inner ℂ v v‖ := by
      rw [← e]
      simp
    rw [h2, hinner]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Gk_nonneg m n)]
  refine h1.trans ?_
  exact schur_finite S Gk (fun m n => gram_nonneg _ _) (fun m n => gram_symm _ _) wt wt_pos
    _ (fun m _ => row_sum_tail hb S hS m) (fun n => ‖c n‖)

/-- **Bessel-type inequality on a coprime tail.** For finite `S ⊆ ℕ₊` of tail indices,
`∑_{n∈S} |⟪g_n, x⟫|² ≤ (φ(b)/b) C ‖x‖²`. -/
theorem bessel_tail {b : ℕ} (hb : 0 < b) (S : Finset ℕ+) (hS : ∀ n ∈ S, Tail b n) (x : H) :
    ∑ n ∈ S, ‖inner ℂ (gL n) x‖ ^ 2 ≤ (((Nat.totient b : ℝ) / b) * schurC) * ‖x‖ ^ 2 := by
  set κC : ℝ := ((Nat.totient b : ℝ) / b) * schurC with hκC
  set c : ℕ+ → ℂ := fun n => inner ℂ (gL n) x with hc
  set s : ℝ := ∑ n ∈ S, ‖c n‖ ^ 2 with hs
  set v : H := ∑ n ∈ S, c n • gL n with hv
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hvx : inner ℂ v x = (s : ℂ) := by
    rw [hv, sum_inner, hs]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_left]
    simp only [hc]
    rw [Complex.conj_mul']
  have h1 : s ≤ ‖v‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v x
    rw [hvx] at this
    simpa [abs_of_nonneg hs0] using this
  have h2 : ‖v‖ ^ 2 ≤ κC * s := norm_sq_sum_tail_le hb S hS c
  have hκ0 : 0 ≤ κC := mul_nonneg (by positivity) schurC_nonneg
  have h3 : s ^ 2 ≤ (κC * s) * ‖x‖ ^ 2 := by
    calc s ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hs0 h1 2
      _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ (κC * s) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : s * s ≤ s * (κC * ‖x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

end GppPhiG1SieveTail
