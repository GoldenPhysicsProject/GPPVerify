/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.RhoBarEnclosure
import GppVerify.Upstream.DigammaVerticalBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Derivatives of `ρ̄` and their bounds

`rhoBar t = rhoBar 0 + ∑' n, t² / ((n + 1/4) * (4 (n + 1/4)² + t²))` from the Gauss
series real parts (`Complex.DigammaVertical.hasSum_reTerm`) at `a = 1/4`, `b = t/2`
minus `b = 0`. Termwise differentiation gives the derivative chain `rhoDeriv j`, with
`|rhoTerm j n t| ≤ C j / (n + 1/4) ^ (j + 1)` and `∑' n, 1 / (n + 1/4) ^ (j + 1)
≤ 4 ^ (j + 1) + 2`, hence explicit bounds on `rhoDeriv j` for `j ≤ 4`.
-/

open Set Filter Topology GppPacketPairing GppWindowCancellation

namespace GppRhoDeriv

/-- The `j`-th derivative of the `n`-th kinetic-series term, `c = n + 1/4`. -/
noncomputable def rhoTerm : ℕ → ℕ → ℝ → ℝ
  | 0, n, t => t ^ 2 / ((n + 1 / 4) * (4 * (n + 1 / 4) ^ 2 + t ^ 2))
  | 1, n, t => 8 * (n + 1 / 4) * t / (4 * (n + 1 / 4) ^ 2 + t ^ 2) ^ 2
  | 2, n, t => 8 * (n + 1 / 4) * (4 * (n + 1 / 4) ^ 2 - 3 * t ^ 2)
      / (4 * (n + 1 / 4) ^ 2 + t ^ 2) ^ 3
  | 3, n, t => 96 * (n + 1 / 4) * t * (t ^ 2 - 4 * (n + 1 / 4) ^ 2)
      / (4 * (n + 1 / 4) ^ 2 + t ^ 2) ^ 4
  | 4, n, t => -96 * (n + 1 / 4)
      * (5 * t ^ 4 - 40 * (n + 1 / 4) ^ 2 * t ^ 2 + 16 * (n + 1 / 4) ^ 4)
      / (4 * (n + 1 / 4) ^ 2 + t ^ 2) ^ 5
  | _ + 5, _, _ => 0

/-- Term bound constants. -/
noncomputable def rhoC : ℕ → ℝ
  | 0 => 1
  | 1 => 2 / 5
  | 2 => 3 / 5
  | 3 => 2 / 3
  | 4 => 8 / 5
  | _ + 5 => 0

/-- Bounds on `rhoDeriv j`. -/
noncomputable def rhoBound : ℕ → ℝ
  | 0 => 27 / 5
  | 1 => 36 / 5
  | 2 => 198 / 5
  | 3 => 172
  | 4 => 8208 / 5
  | _ + 5 => 0

/-- The derivative chain of `rhoBar`. -/
noncomputable def rhoDeriv : ℕ → ℝ → ℝ
  | 0 => rhoBar
  | j + 1 => fun t => ∑' n, rhoTerm (j + 1) n t

theorem rhoC_nonneg {j : ℕ} (hj : j ≤ 4) : 0 ≤ rhoC j := by
  interval_cases j <;> norm_num [rhoC]

set_option maxHeartbeats 1600000 in
/-- Termwise bound `|rhoTerm j n t| ≤ rhoC j / (n + 1/4) ^ (j + 1)`. -/
theorem abs_rhoTerm_le {j n : ℕ} (hj : j ≤ 4) (t : ℝ) :
    |rhoTerm j n t| ≤ rhoC j / ((n : ℝ) + 1 / 4) ^ (j + 1) := by
  set c : ℝ := n + 1 / 4 with hc
  have hcpos : 0 < c := by positivity
  have hD : (0 : ℝ) < 4 * c ^ 2 + t ^ 2 := by positivity
  interval_cases j
  · simp only [rhoTerm, rhoC]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ c * (4 * c ^ 2 + t ^ 2))]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < c * (4 * c ^ 2 + t ^ 2))]
    have h1 : t ^ 2 ≤ 4 * c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg c]
    calc t ^ 2 ≤ 4 * c ^ 2 + t ^ 2 := h1
      _ = 1 / c ^ (0 + 1) * (c * (4 * c ^ 2 + t ^ 2)) := by field_simp; ring
  · simp only [rhoTerm, rhoC]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (4 * c ^ 2 + t ^ 2) ^ 2)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (4 * c ^ 2 + t ^ 2) ^ 2)]
    have hnum : |8 * c * t| = 8 * c * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos hcpos]
      norm_num
    rw [hnum]
    have key : 8 * c * |t| ≤ 2 / 5 / c ^ (1 + 1) * (4 * c ^ 2 + t ^ 2) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < c ^ (1 + 1))]
      nlinarith [sq_nonneg (|t| - c), sq_nonneg (|t| ^ 2 - 4 * c ^ 2 / 3), sq_abs t,
        mul_nonneg hcpos.le (abs_nonneg t), pow_nonneg hcpos.le 2,
        pow_nonneg (abs_nonneg t) 2,
        mul_nonneg (sq_nonneg (|t| - c)) (sq_nonneg c),
        mul_nonneg (abs_nonneg t) (sq_nonneg (t ^ 2 - 4 * c ^ 2))]
    exact key
  · simp only [rhoTerm, rhoC]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (4 * c ^ 2 + t ^ 2) ^ 3)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (4 * c ^ 2 + t ^ 2) ^ 3)]
    have key : |8 * c * (4 * c ^ 2 - 3 * t ^ 2)|
        ≤ 3 / 5 / c ^ (2 + 1) * (4 * c ^ 2 + t ^ 2) ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < c ^ (2 + 1)),
        ← abs_of_nonneg (pow_nonneg hcpos.le (2 + 1)), ← abs_mul, abs_le]
      constructor <;>
        nlinarith [sq_nonneg (t ^ 2 - 4 * c ^ 2), sq_nonneg c, sq_nonneg t,
          pow_nonneg hcpos.le 2, pow_nonneg (sq_nonneg t) 2,
          mul_nonneg (sq_nonneg c) (sq_nonneg t),
          mul_nonneg (sq_nonneg (t ^ 2 - 4 * c ^ 2)) (sq_nonneg c)]
    exact key
  · simp only [rhoTerm, rhoC]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (4 * c ^ 2 + t ^ 2) ^ 4)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (4 * c ^ 2 + t ^ 2) ^ 4)]
    have key : |96 * c * t * (t ^ 2 - 4 * c ^ 2)|
        ≤ 2 / 3 / c ^ (3 + 1) * (4 * c ^ 2 + t ^ 2) ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < c ^ (3 + 1))]
      have hnum : |96 * c * t * (t ^ 2 - 4 * c ^ 2)|
          = 96 * c * |t| * |t ^ 2 - 4 * c ^ 2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hcpos]
        norm_num
      rw [hnum]
      show 96 * c * |t| * |t ^ 2 - 4 * c ^ 2| * c ^ 4
        ≤ 2 / 3 * (4 * c ^ 2 + t ^ 2) ^ 4
      rw [← sq_abs t]
      rcases le_total (|t| ^ 2) (4 * c ^ 2) with h | h
      · rw [abs_of_nonpos (by linarith : |t| ^ 2 - 4 * c ^ 2 ≤ 0)]
        nlinarith [mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - c / 2)),
          mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - c)),
          mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - 3 * c / 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| ^ 2 - c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| ^ 2 - 2 * c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| * c - c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 2) (sq_nonneg (|t| ^ 3 - c ^ 3)),
          mul_nonneg (pow_nonneg hcpos.le 2) (sq_nonneg (|t| ^ 2 * c - 2 * c ^ 3)),
          sq_nonneg (|t| ^ 4 - 4 * c ^ 4),
          mul_nonneg (pow_nonneg hcpos.le 7) (abs_nonneg t),
          mul_nonneg (pow_nonneg hcpos.le 5) (pow_nonneg (abs_nonneg t) 3),
          mul_nonneg (pow_nonneg hcpos.le 3) (pow_nonneg (abs_nonneg t) 5),
          mul_nonneg hcpos.le (pow_nonneg (abs_nonneg t) 7),
          pow_nonneg (abs_nonneg t) 8, pow_nonneg hcpos.le 8,
          mul_nonneg (pow_nonneg hcpos.le 4)
            (mul_nonneg (abs_nonneg t) (sq_nonneg (|t| - c))),
          mul_nonneg (pow_nonneg hcpos.le 3)
            (mul_nonneg (abs_nonneg t) (sq_nonneg (|t| ^ 2 - 4 * c ^ 2))), sq_abs t, h]
      · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ |t| ^ 2 - 4 * c ^ 2)]
        nlinarith [mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - c / 2)),
          mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - c)),
          mul_nonneg (pow_nonneg hcpos.le 6) (sq_nonneg (|t| - 3 * c / 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| ^ 2 - c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| ^ 2 - 2 * c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 4) (sq_nonneg (|t| * c - c ^ 2)),
          mul_nonneg (pow_nonneg hcpos.le 2) (sq_nonneg (|t| ^ 3 - c ^ 3)),
          mul_nonneg (pow_nonneg hcpos.le 2) (sq_nonneg (|t| ^ 2 * c - 2 * c ^ 3)),
          sq_nonneg (|t| ^ 4 - 4 * c ^ 4),
          mul_nonneg (pow_nonneg hcpos.le 7) (abs_nonneg t),
          mul_nonneg (pow_nonneg hcpos.le 5) (pow_nonneg (abs_nonneg t) 3),
          mul_nonneg (pow_nonneg hcpos.le 3) (pow_nonneg (abs_nonneg t) 5),
          mul_nonneg hcpos.le (pow_nonneg (abs_nonneg t) 7),
          pow_nonneg (abs_nonneg t) 8, pow_nonneg hcpos.le 8,
          mul_nonneg (pow_nonneg hcpos.le 4)
            (mul_nonneg (abs_nonneg t) (sq_nonneg (|t| - c))),
          mul_nonneg (pow_nonneg hcpos.le 3)
            (mul_nonneg (abs_nonneg t) (sq_nonneg (|t| ^ 2 - 4 * c ^ 2))), sq_abs t, h]
    exact key
  · simp only [rhoTerm, rhoC]
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (4 * c ^ 2 + t ^ 2) ^ 5)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (4 * c ^ 2 + t ^ 2) ^ 5)]
    have key : |-96 * c * (5 * t ^ 4 - 40 * c ^ 2 * t ^ 2 + 16 * c ^ 4)|
        ≤ 8 / 5 / c ^ (4 + 1) * (4 * c ^ 2 + t ^ 2) ^ 5 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < c ^ (4 + 1)),
        ← abs_of_nonneg (pow_nonneg hcpos.le (4 + 1)), ← abs_mul, abs_le]
      constructor <;>
        nlinarith [sq_nonneg (t ^ 2 - c ^ 2), sq_nonneg (t ^ 2 - 2 * c ^ 2),
          mul_nonneg (sq_nonneg (t ^ 2 - c ^ 2)) (pow_nonneg hcpos.le 6),
          mul_nonneg (sq_nonneg (t ^ 2 - 2 * c ^ 2)) (pow_nonneg hcpos.le 6),
          mul_nonneg (pow_nonneg (sq_nonneg t) 5) (pow_nonneg hcpos.le 0),
          mul_nonneg (pow_nonneg (sq_nonneg t) 4) (pow_nonneg hcpos.le 2),
          mul_nonneg (pow_nonneg (sq_nonneg t) 3) (pow_nonneg hcpos.le 4),
          mul_nonneg (pow_nonneg (sq_nonneg t) 2) (pow_nonneg hcpos.le 6),
          mul_nonneg (sq_nonneg t) (pow_nonneg hcpos.le 8),
          pow_nonneg hcpos.le 10]
    exact key

theorem summable_one_div_sq_shift : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have h : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine h.congr fun n => ?_
  push_cast
  ring

theorem tsum_one_div_sq_shift_le : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := hasSum_zeta_two
  have hsplit := h.summable.sum_add_tsum_nat_add 1
  rw [h.tsum_eq] at hsplit
  have hterm : (∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) = 0 := by simp
  rw [hterm, zero_add] at hsplit
  have heq : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2)
      = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [heq, hsplit]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have h1 : Real.pi ≤ 3.141593 := Real.pi_lt_d6.le
    nlinarith [Real.pi_pos, h1]
  exact hpi

theorem summable_rho_majorant {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    Summable fun n : ℕ => rhoC j / ((n : ℝ) + 1 / 4) ^ (j + 1) := by
  refine Summable.of_norm_bounded
    (summable_one_div_sq_shift.mul_left (rhoC j * 4 ^ (j + 1))) fun n => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : 0 ≤ rhoC j := rhoC_nonneg hj4
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbase : ((n : ℝ) + 1) ^ 2 / 4 ^ (j + 1) ≤ ((n : ℝ) + 1 / 4) ^ (j + 1) := by
    have h1 : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 / 4 := by linarith
    have h2 : (((n : ℝ) + 1) / 4) ^ (j + 1) ≤ ((n : ℝ) + 1 / 4) ^ (j + 1) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : ((n : ℝ) + 1) ^ 2 / 4 ^ (j + 1) ≤ (((n : ℝ) + 1) / 4) ^ (j + 1) := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (n : ℝ) + 1) (by omega : 2 ≤ j + 1)
    exact le_trans h3 h2
  calc rhoC j / ((n : ℝ) + 1 / 4) ^ (j + 1)
      ≤ rhoC j / (((n : ℝ) + 1) ^ 2 / 4 ^ (j + 1)) :=
        div_le_div_of_nonneg_left hC (by positivity) hbase
    _ = rhoC j * 4 ^ (j + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
        field_simp

theorem summable_rhoTerm {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (t : ℝ) :
    Summable fun n => rhoTerm j n t :=
  Summable.of_norm_bounded (summable_rho_majorant hj1 hj4) fun n => by
    rw [Real.norm_eq_abs]
    exact abs_rhoTerm_le hj4 t

set_option maxHeartbeats 800000 in
/-- `∑' n, rhoC j / (n + 1/4) ^ (j + 1) ≤ rhoC j * (4 ^ (j + 1) + 2)`. -/
theorem tsum_rho_majorant_le {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ∑' n : ℕ, rhoC j / ((n : ℝ) + 1 / 4) ^ (j + 1)
      ≤ rhoC j * (4 ^ (j + 1) + 2) := by
  have hsumm := summable_rho_majorant hj1 hj4
  have hsplit := hsumm.sum_add_tsum_nat_add 1
  rw [← hsplit]
  have h0 : (∑ i ∈ Finset.range 1, rhoC j / ((i : ℝ) + 1 / 4) ^ (j + 1))
      = rhoC j * 4 ^ (j + 1) := by
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add]
    field_simp
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [h0]
  have htail : (∑' n : ℕ, rhoC j / (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ (j + 1))
      ≤ rhoC j * 2 := by
    have hterm : ∀ n : ℕ, rhoC j / (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ (j + 1)
        ≤ rhoC j * (1 / ((n : ℝ) + 1) ^ 2) := by
      intro n
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hC : 0 ≤ rhoC j := rhoC_nonneg hj4
      have hbase : ((n : ℝ) + 1) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ (j + 1) := by
        push_cast
        refine le_trans (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (n : ℝ) + 1)
          (by omega : 2 ≤ j + 1)) ?_
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      calc rhoC j / (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ (j + 1)
          ≤ rhoC j / ((n : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_left hC (by positivity) hbase
        _ = rhoC j * (1 / ((n : ℝ) + 1) ^ 2) := by ring
    calc (∑' n : ℕ, rhoC j / (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ (j + 1))
        ≤ ∑' n : ℕ, rhoC j * (1 / ((n : ℝ) + 1) ^ 2) :=
          ((summable_nat_add_iff 1).mpr hsumm).tsum_le_tsum hterm
            (summable_one_div_sq_shift.mul_left _)
      _ = rhoC j * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := tsum_mul_left
      _ ≤ rhoC j * 2 :=
          mul_le_mul_of_nonneg_left tsum_one_div_sq_shift_le (rhoC_nonneg hj4)
  have hC : 0 ≤ rhoC j := rhoC_nonneg hj4
  linarith [htail]

/-- The kinetic series for `rhoBar`. -/
theorem rhoBar_eq_series (t : ℝ) :
    rhoBar t = rhoBar 0 + ∑' n, rhoTerm 0 n t := by
  have h1 := Complex.DigammaVertical.hasSum_reTerm (a := 1 / 4) (b := t / 2)
    (by norm_num)
  have h0 := Complex.DigammaVertical.hasSum_reTerm (a := 1 / 4) (b := 0)
    (by norm_num)
  have hdiff := h1.sub h0
  -- termwise difference is `rhoTerm 0 (n+1) t`
  have hterm : ∀ n : ℕ, Complex.DigammaVertical.reTerm (1 / 4) (t / 2) n
        - Complex.DigammaVertical.reTerm (1 / 4) 0 n
      = rhoTerm 0 (n + 1) t := by
    intro n
    simp only [Complex.DigammaVertical.reTerm, rhoTerm]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : ((n : ℝ) + 1 + 1 / 4) ≠ 0 := by positivity
    have hD : ((n : ℝ) + 1 + 1 / 4) ^ 2 + (t / 2) ^ 2 ≠ 0 := by positivity
    have hD0 : ((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hdiff := hdiff.congr_fun (fun n => (hterm n).symm)
  -- value side
  have hval : (Complex.digamma ⟨1 / 4, t / 2⟩).re
        + Real.eulerMascheroniConstant + (1 / 4) / ((1 / 4) ^ 2 + (t / 2) ^ 2)
        - ((Complex.digamma ⟨1 / 4, 0⟩).re
          + Real.eulerMascheroniConstant + (1 / 4) / ((1 / 4) ^ 2 + 0 ^ 2))
      = (rhoBar t - rhoBar 0) - rhoTerm 0 0 t := by
    have hz1 : rhoBar t = (Complex.digamma ⟨1 / 4, t / 2⟩).re - Real.log Real.pi := by
      unfold rhoBar
      rw [GppArchimedeanFrequencySplit.zq_eq]
    have hz0 : rhoBar 0 = (Complex.digamma ⟨1 / 4, 0⟩).re - Real.log Real.pi := by
      unfold rhoBar
      rw [GppArchimedeanFrequencySplit.zq_eq]
      norm_num
    rw [hz1, hz0]
    simp only [rhoTerm]
    norm_num
    field_simp
    ring
  rw [hval] at hdiff
  have hsumm : Summable fun n => rhoTerm 0 n t := by
    have h := hdiff.summable
    refine (summable_nat_add_iff 1).mp ?_
    refine h.congr fun n => ?_
    rw [add_comm]
  have hsplit := hsumm.sum_add_tsum_nat_add 1
  rw [hdiff.tsum_eq] at hsplit
  have hfirst : (∑ i ∈ Finset.range 1, rhoTerm 0 i t) = rhoTerm 0 0 t := by
    simp
  rw [hfirst] at hsplit
  have hshift : (∑' n, rhoTerm 0 (n + 1) t) = ∑' n, rhoTerm 0 (n + 1) t := rfl
  linarith [hsplit]

theorem hasDerivAt_rhoTerm {j n : ℕ} (hj : j ≤ 3) (t : ℝ) :
    HasDerivAt (rhoTerm j n) (rhoTerm (j + 1) n t) t := by
  set c : ℝ := n + 1 / 4 with hc
  have hcpos : 0 < c := by positivity
  have hD : (4 * c ^ 2 + t ^ 2) ≠ 0 := by positivity
  interval_cases j
  · have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hbase : HasDerivAt (fun s : ℝ => 4 * c ^ 2 + s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (4 * c ^ 2)).add (hasDerivAt_pow 2 t)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.add_apply]
      · simp
    have hden : HasDerivAt (fun s : ℝ => c * (4 * c ^ 2 + s ^ 2)) (c * (2 * t)) t :=
      hbase.const_mul c
    have h := hnum.div hden (by positivity)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp only [rhoTerm, Pi.div_apply]
      rw [← hc]
    · simp only [rhoTerm]
      field_simp
      ring
  · have hnum : HasDerivAt (fun s : ℝ => 8 * c * s) (8 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (8 * c)
    have hbase : HasDerivAt (fun s : ℝ => 4 * c ^ 2 + s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (4 * c ^ 2)).add (hasDerivAt_pow 2 t)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.add_apply]
      · simp
    have hden : HasDerivAt (fun s : ℝ => (4 * c ^ 2 + s ^ 2) ^ 2)
        (2 * (4 * c ^ 2 + t ^ 2) * (2 * t)) t := by
      have h := hbase.pow 2
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.pow_apply]
      · ring
    have h := hnum.div hden (by positivity)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp only [rhoTerm, Pi.div_apply]
      rw [← hc]
    · simp only [rhoTerm]
      field_simp
      ring
  · have hnum : HasDerivAt (fun s : ℝ => 8 * c * (4 * c ^ 2 - 3 * s ^ 2))
        (8 * c * (-6 * t)) t := by
      refine HasDerivAt.const_mul _ ?_
      have h := (hasDerivAt_const t (4 * c ^ 2)).sub
        ((hasDerivAt_pow 2 t).const_mul 3)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.sub_apply, Pi.mul_apply]
      · simp
        ring
    have hbase : HasDerivAt (fun s : ℝ => 4 * c ^ 2 + s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (4 * c ^ 2)).add (hasDerivAt_pow 2 t)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.add_apply]
      · simp
    have hden : HasDerivAt (fun s : ℝ => (4 * c ^ 2 + s ^ 2) ^ 3)
        (3 * (4 * c ^ 2 + t ^ 2) ^ 2 * (2 * t)) t := by
      have h := hbase.pow 3
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.pow_apply]
      · ring
    have h := hnum.div hden (by positivity)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp only [rhoTerm, Pi.div_apply]
      rw [← hc]
    · simp only [rhoTerm]
      field_simp
      ring
  · have hnum : HasDerivAt (fun s : ℝ => 96 * c * s * (s ^ 2 - 4 * c ^ 2))
        (96 * c * (3 * t ^ 2 - 4 * c ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * (s ^ 2 - 4 * c ^ 2))
          (3 * t ^ 2 - 4 * c ^ 2) t := by
        have ha := hasDerivAt_id t
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 - 4 * c ^ 2) (2 * t) t := by
          have h := (hasDerivAt_pow 2 t).sub (hasDerivAt_const t (4 * c ^ 2))
          refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards with s
            simp [Pi.sub_apply]
          · simp
        have h := ha.mul hb
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      have h := h1.const_mul (96 * c)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        ring
      · ring
    have hbase : HasDerivAt (fun s : ℝ => 4 * c ^ 2 + s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (4 * c ^ 2)).add (hasDerivAt_pow 2 t)
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.add_apply]
      · simp
    have hden : HasDerivAt (fun s : ℝ => (4 * c ^ 2 + s ^ 2) ^ 4)
        (4 * (4 * c ^ 2 + t ^ 2) ^ 3 * (2 * t)) t := by
      have h := hbase.pow 4
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with s
        simp [Pi.pow_apply]
      · ring
    have h := hnum.div hden (by positivity)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp only [rhoTerm, Pi.div_apply]
      rw [← hc]
    · simp only [rhoTerm]
      field_simp
      ring

theorem hasDerivAt_rhoDeriv {j : ℕ} (hj : j ≤ 3) (t : ℝ) :
    HasDerivAt (rhoDeriv j) (rhoDeriv (j + 1) t) t := by
  interval_cases j
  · have heq : rhoDeriv 0 = fun s => rhoBar 0 + ∑' n, rhoTerm 0 n s := by
      funext s
      simp only [rhoDeriv]
      rw [rhoBar_eq_series s]
    rw [heq]
    have h := hasDerivAt_tsum (u := fun n : ℕ => rhoC 1 / ((n : ℝ) + 1 / 4) ^ (1 + 1))
      (g := fun n : ℕ => rhoTerm 0 n) (g' := fun n : ℕ => fun s => rhoTerm 1 n s)
      (summable_rho_majorant (by norm_num) (by norm_num))
      (fun n s => hasDerivAt_rhoTerm (by norm_num) s)
      (fun n s => by
        rw [Real.norm_eq_abs]
        exact abs_rhoTerm_le (j := 1) (by norm_num) s)
      (by
        have hs : Summable fun n => rhoTerm 0 n 0 := by
          refine Summable.of_norm_bounded
            (summable_rho_majorant (by norm_num : 1 ≤ 1) (by norm_num)) fun n => ?_
          rw [Real.norm_eq_abs]
          simp only [rhoTerm, rhoC]
          norm_num
          positivity
        exact hs)
      t
    have hconst : HasDerivAt (fun _ : ℝ => rhoBar 0) 0 t := hasDerivAt_const t _
    have := hconst.add h
    refine this.congr_deriv ?_
    simp [rhoDeriv]
  · have heq : rhoDeriv 1 = fun s => ∑' n, rhoTerm 1 n s := rfl
    rw [heq]
    have h := hasDerivAt_tsum (u := fun n : ℕ => rhoC 2 / ((n : ℝ) + 1 / 4) ^ (2 + 1))
      (g := fun n : ℕ => rhoTerm 1 n) (g' := fun n : ℕ => fun s => rhoTerm 2 n s)
      (summable_rho_majorant (by norm_num) (by norm_num))
      (fun n s => hasDerivAt_rhoTerm (by norm_num) s)
      (fun n s => by
        rw [Real.norm_eq_abs]
        exact abs_rhoTerm_le (j := 2) (by norm_num) s)
      (summable_rhoTerm (j := 1) (by norm_num) (by norm_num) t) t
    refine h.congr_deriv ?_
    simp [rhoDeriv]
  · have heq : rhoDeriv 2 = fun s => ∑' n, rhoTerm 2 n s := rfl
    rw [heq]
    have h := hasDerivAt_tsum (u := fun n : ℕ => rhoC 3 / ((n : ℝ) + 1 / 4) ^ (3 + 1))
      (g := fun n : ℕ => rhoTerm 2 n) (g' := fun n : ℕ => fun s => rhoTerm 3 n s)
      (summable_rho_majorant (by norm_num) (by norm_num))
      (fun n s => hasDerivAt_rhoTerm (by norm_num) s)
      (fun n s => by
        rw [Real.norm_eq_abs]
        exact abs_rhoTerm_le (j := 3) (by norm_num) s)
      (summable_rhoTerm (j := 2) (by norm_num) (by norm_num) t) t
    refine h.congr_deriv ?_
    simp [rhoDeriv]
  · have heq : rhoDeriv 3 = fun s => ∑' n, rhoTerm 3 n s := rfl
    rw [heq]
    have h := hasDerivAt_tsum (u := fun n : ℕ => rhoC 4 / ((n : ℝ) + 1 / 4) ^ (4 + 1))
      (g := fun n : ℕ => rhoTerm 3 n) (g' := fun n : ℕ => fun s => rhoTerm 4 n s)
      (summable_rho_majorant (by norm_num) (by norm_num))
      (fun n s => hasDerivAt_rhoTerm (by norm_num) s)
      (fun n s => by
        rw [Real.norm_eq_abs]
        exact abs_rhoTerm_le (j := 4) (by norm_num) s)
      (summable_rhoTerm (j := 3) (by norm_num) (by norm_num) t) t
    refine h.congr_deriv ?_
    simp [rhoDeriv]

set_option maxHeartbeats 1600000 in
theorem abs_rhoDeriv_le {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (t : ℝ) :
    |rhoDeriv j t| ≤ rhoBound j := by
  have htsum : |∑' n : ℕ, rhoTerm j n t|
      ≤ ∑' n : ℕ, rhoC j / ((n : ℝ) + 1 / 4) ^ (j + 1) := by
    have hsumm : Summable fun n : ℕ => rhoTerm j n t :=
      Summable.of_norm_bounded (summable_rho_majorant hj1 hj4) fun n => by
        rw [Real.norm_eq_abs]
        exact abs_rhoTerm_le hj4 t
    have hnorm := norm_tsum_le_tsum_norm hsumm.norm
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm ?_
    refine Summable.tsum_le_tsum (fun n => ?_) hsumm.norm
      (summable_rho_majorant hj1 hj4)
    rw [Real.norm_eq_abs]
    exact abs_rhoTerm_le hj4 t
  have hbound := tsum_rho_majorant_le hj1 hj4
  interval_cases j
  · norm_num [rhoC] at hbound htsum
    show |∑' n : ℕ, rhoTerm 1 n t| ≤ 36 / 5
    refine le_trans htsum (by linarith [hbound])
  · norm_num [rhoC] at hbound htsum
    show |∑' n : ℕ, rhoTerm 2 n t| ≤ 198 / 5
    refine le_trans htsum (by linarith [hbound])
  · norm_num [rhoC] at hbound htsum
    show |∑' n : ℕ, rhoTerm 3 n t| ≤ 172
    refine le_trans htsum (by linarith [hbound])
  · norm_num [rhoC] at hbound htsum
    show |∑' n : ℕ, rhoTerm 4 n t| ≤ 8208 / 5
    refine le_trans htsum (by linarith [hbound])

end GppRhoDeriv

#print axioms GppRhoDeriv.hasDerivAt_rhoDeriv
#print axioms GppRhoDeriv.abs_rhoDeriv_le
