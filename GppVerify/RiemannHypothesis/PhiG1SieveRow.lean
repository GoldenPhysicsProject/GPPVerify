/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Schur
import GppVerify.RiemannHypothesis.PhiG1SieveBlock

/-!
# Theta-kernel Euler sieve, layer 5: Schur row sums over a coprime tail

For a modulus `b ≥ 1`, a real `m > 0` and a finite set `S` of integers `n > b` coprime to `b`,
`∑_{n ∈ S} G_{m,n} n^{-1/2} ≤ (φ(b)/b) · C · m^{-1/2}`,
with the exact Schur constant `C = Γ(1/4)² / (4 √π)`.  The proof is the row-sum bound of
`GppPhiG1Schur.row_sum_le` with the slice comparison `GppPhiG1SieveBlock.block_sum_le`
in place of the plain sum–integral comparison.
-/

noncomputable section

namespace GppPhiG1SieveRow

open MeasureTheory Set Real GppPhiG1Schur GppPhiG1SieveBlock

/-- The sum of slices over a coprime tail is at most `φ(b)/b` times the full slice integral. -/
theorem sum_slice_coprime_le {x : ℝ} (hx : 0 < x) {b : ℕ} (hb : 0 < b) (S : Finset ℕ)
    (hS : ∀ n ∈ S, b < n ∧ Nat.Coprime b n) :
    ∑ n ∈ S, slice x (n : ℝ) ≤ ((Nat.totient b : ℝ) / b) *
      ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4)) := by
  have hb' : 0 < π * x ^ 2 := by positivity
  have hint : IntegrableOn (slice x) (Ioi 0) := integrableOn_theta hb'
  have h := block_sum_le (slice_antitoneOn x) (fun t ht => slice_nonneg x ht.le) hint hb S hS
  have hI : ∫ t in Ioi (0 : ℝ), slice x t =
      (π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) := by
    have := integral_theta hb'
    simpa [slice_eq, neg_mul] using this
  rw [hI] at h
  exact h

/-- **Row sums over a coprime tail, exact constant.** -/
theorem row_sum_coprime_le {m : ℝ} (hm : 0 < m) {b : ℕ} (hb : 0 < b) (S : Finset ℕ)
    (hS : ∀ n ∈ S, b < n ∧ Nat.Coprime b n) :
    ∑ n ∈ S, gram m (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ((Nat.totient b : ℝ) / b) * (schurC * m ^ (-(1 / 2 : ℝ))) := by
  have hmpos : 0 < π * m ^ 2 := by positivity
  have hnpos : ∀ n ∈ S, (0 : ℝ) < (n : ℝ) := fun n hn => by
    have := (hS n hn).1
    exact_mod_cast (by omega : 0 < n)
  have hsplit : ∀ (n x : ℝ), Real.exp (-(π * (m ^ 2 + n ^ 2)) * x ^ 2) =
      Real.exp (-(π * m ^ 2) * x ^ 2) * Real.exp (-(π * x ^ 2) * n ^ 2) := by
    intro n x
    rw [← Real.exp_add]
    congr 1
    ring
  have hterm : ∀ n ∈ S, gram m (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(π * m ^ 2) * x ^ 2) * slice x (n : ℝ) := by
    intro n hn
    have hk := hnpos n hn
    have hs : 0 < m ^ 2 + (n : ℝ) ^ 2 := by positivity
    rw [← integral_gram hs, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [slice_eq]
    rw [hsplit]
    ring
  have hint : ∀ n ∈ S, IntegrableOn
      (fun x : ℝ => Real.exp (-(π * m ^ 2) * x ^ 2) * slice x (n : ℝ)) (Ioi 0) := by
    intro n hn
    have hk := hnpos n hn
    have hs : 0 < π * (m ^ 2 + (n : ℝ) ^ 2) := by positivity
    have h : IntegrableOn (fun x : ℝ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(π * (m ^ 2 + (n : ℝ) ^ 2)) * x ^ 2)) (Ioi 0) :=
      ((integrable_exp_neg_mul_sq hs).integrableOn (s := Ioi (0 : ℝ))).const_mul
        ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [slice_eq]
    rw [hsplit]
    ring
  set c : ℝ := π ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) with hc
  have hrhs : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(π * m ^ 2) * x ^ 2) *
      ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4)) =
      c * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * m ^ 2) * x ^ 2)) := by
    intro x hx
    rw [rpow_quarter_sq hx, hc]
    ring
  have hrint : IntegrableOn (fun x : ℝ => Real.exp (-(π * m ^ 2) * x ^ 2) *
      ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => c * (x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(π * m ^ 2) * x ^ 2))) (Ioi 0) := (integrableOn_theta hmpos).const_mul c
    exact h.congr_fun (fun x hx => (hrhs x hx).symm) measurableSet_Ioi
  set κ : ℝ := (Nat.totient b : ℝ) / b with hκ
  have hκ0 : 0 ≤ κ := by positivity
  calc ∑ n ∈ S, gram m (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      = ∑ n ∈ S, ∫ x in Ioi (0 : ℝ),
          Real.exp (-(π * m ^ 2) * x ^ 2) * slice x (n : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = ∫ x in Ioi (0 : ℝ), ∑ n ∈ S,
          Real.exp (-(π * m ^ 2) * x ^ 2) * slice x (n : ℝ) :=
        (integral_finsetSum _ hint).symm
    _ ≤ ∫ x in Ioi (0 : ℝ), κ * (Real.exp (-(π * m ^ 2) * x ^ 2) *
          ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))) := by
        refine setIntegral_mono_on (integrable_finsetSum _ hint) (hrint.const_mul κ)
          measurableSet_Ioi (fun x hx => ?_)
        rw [← Finset.mul_sum]
        calc Real.exp (-(π * m ^ 2) * x ^ 2) * ∑ n ∈ S, slice x (n : ℝ)
            ≤ Real.exp (-(π * m ^ 2) * x ^ 2) * (κ *
              ((π * x ^ 2) ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))) :=
              mul_le_mul_of_nonneg_left (sum_slice_coprime_le hx hb S hS) (Real.exp_pos _).le
          _ = _ := by ring
    _ = κ * (c * ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * m ^ 2) * x ^ 2)) := by
        rw [integral_const_mul]
        congr 1
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi hrhs
    _ = κ * (schurC * m ^ (-(1 / 2 : ℝ))) := by
        congr 1
        rw [integral_theta hmpos, rpow_quarter_sq hm, hc, schurC]
        have h4 := pi_quarter_sq
        have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
        calc π ^ (-(1 / 4 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4) *
              (π ^ (-(1 / 4 : ℝ)) * m ^ (-(1 / 2 : ℝ)) * (1 / 2) * Real.Gamma (1 / 4))
            = (π ^ (-(1 / 4 : ℝ)) * π ^ (-(1 / 4 : ℝ))) * (Real.Gamma (1 / 4)) ^ 2 / 4 *
                m ^ (-(1 / 2 : ℝ)) := by ring
          _ = _ := by rw [h4]; field_simp

end GppPhiG1SieveRow
