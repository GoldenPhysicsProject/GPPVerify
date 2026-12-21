/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import Mathlib.NumberTheory.Primorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Totient

/-!
# Theta-kernel Euler sieve, layer 4: the block comparison

For a nonincreasing nonnegative integrable `f` on `(0,∞)`, a modulus `b ≥ 1` and a finite set
`S` of integers `n > b` coprime to `b`:
`∑_{n ∈ S} f(n) ≤ (φ(b)/b) ∫₀^∞ f`.
Each block `(jb, (j+1)b]` (`j ≥ 1`) holds exactly `φ(b)` integers coprime to `b`, each with
`f(n) ≤ f(jb)`, and `b f(jb) ≤ ∫_{(j-1)b}^{jb} f`.
-/

noncomputable section

namespace GppPhiG1SieveBlock

open MeasureTheory Set Finset

/-- Blocks: every integer `n > b` lies in `Ico (j b + 1) (j b + 1 + b)` for `j = (n-1)/b ≥ 1`. -/
theorem mem_block {b n : ℕ} (hb : 0 < b) (hn : b < n) :
    1 ≤ (n - 1) / b ∧ (n - 1) / b * b + 1 ≤ n ∧ n < (n - 1) / b * b + 1 + b := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.one_le_div_iff hb).mpr (by omega)
  · have := Nat.div_mul_le_self (n - 1) b
    omega
  · have := Nat.lt_div_mul_add (a := n - 1) hb
    omega

/-- One block. -/
theorem block_card_le {b : ℕ} (j : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, j * b + 1 ≤ n ∧ n < j * b + 1 + b ∧ Nat.Coprime b n) :
    T.card ≤ Nat.totient b := by
  have hsub : T ⊆ (Finset.Ico (j * b + 1) (j * b + 1 + b)).filter (fun x => Nat.Coprime b x) := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hT n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h1, h2⟩, h3⟩
  calc T.card ≤ ((Finset.Ico (j * b + 1) (j * b + 1 + b)).filter (fun x => Nat.Coprime b x)).card :=
        Finset.card_le_card hsub
    _ = Nat.totient b := Nat.filter_coprime_Ico_eq_totient b (j * b + 1)

/-- **Block comparison.** For `f` nonincreasing, nonnegative and integrable on `(0,∞)`, and a
finite `S` of integers `n > b` coprime to `b`, `∑_{n∈S} f(n) ≤ (φ(b)/b) ∫₀^∞ f`. -/
theorem block_sum_le {f : ℝ → ℝ} (hanti : AntitoneOn f (Ioi 0)) (hnn : ∀ t, 0 < t → 0 ≤ f t)
    (hint : IntegrableOn f (Ioi 0)) {b : ℕ} (hb : 0 < b) (S : Finset ℕ)
    (hS : ∀ n ∈ S, b < n ∧ Nat.Coprime b n) :
    ∑ n ∈ S, f (n : ℝ) ≤ ((Nat.totient b : ℝ) / b) * ∫ t in Ioi (0 : ℝ), f t := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set g : ℕ → ℕ := fun n => (n - 1) / b - 1 with hg
  set J : ℕ := S.sup g + 1 with hJ
  have hmaps : ∀ n ∈ S, g n ∈ Finset.range J := fun n hn => by
    simp only [Finset.mem_range, hJ]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := g) hn)
  have hfib : ∑ n ∈ S, f (n : ℝ) = ∑ k ∈ Finset.range J, ∑ n ∈ S.filter (fun n => g n = k), f (n : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  -- block facts: for `n ∈ S` with `g n = k`
  have hblk : ∀ k n, n ∈ S → g n = k →
      (k + 1) * b + 1 ≤ n ∧ n < (k + 1) * b + 1 + b := by
    intro k n hn hk
    obtain ⟨h1, h2, h3⟩ := mem_block hb (hS n hn).1
    have hq : (n - 1) / b = k + 1 := by simp only [hg] at hk; omega
    rw [hq] at h2 h3
    exact ⟨h2, h3⟩
  have hbound : ∀ k ∈ Finset.range J, ∑ n ∈ S.filter (fun n => g n = k), f (n : ℝ) ≤
      ((Nat.totient b : ℝ) / b) * ∫ t in ((k : ℝ) * b)..(((k : ℝ) + 1) * b), f t := by
    intro k _
    set T := S.filter (fun n => g n = k) with hT
    have hcard : T.card ≤ Nat.totient b := by
      refine block_card_le (k + 1) T fun n hn => ?_
      rw [hT, Finset.mem_filter] at hn
      obtain ⟨h1, h2⟩ := hblk k n hn.1 hn.2
      exact ⟨h1, h2, (hS n hn.1).2⟩
    have hpt : ∀ n ∈ T, f (n : ℝ) ≤ f (((k : ℝ) + 1) * b) := by
      intro n hn
      rw [hT, Finset.mem_filter] at hn
      obtain ⟨h1, _⟩ := hblk k n hn.1 hn.2
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) * b := by positivity
      have hle : (((k : ℝ) + 1) * b) ≤ (n : ℝ) := by
        have : (((k + 1) * b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (k + 1) * b ≤ n)
        push_cast at this
        exact this
      exact hanti hpos (lt_of_lt_of_le hpos hle) hle
    have h0 : 0 ≤ f (((k : ℝ) + 1) * b) := hnn _ (by positivity)
    calc ∑ n ∈ T, f (n : ℝ) ≤ ∑ _n ∈ T, f (((k : ℝ) + 1) * b) := Finset.sum_le_sum hpt
      _ = T.card * f (((k : ℝ) + 1) * b) := by simp
      _ ≤ (Nat.totient b : ℝ) * f (((k : ℝ) + 1) * b) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0
      _ = ((Nat.totient b : ℝ) / b) * ((b : ℝ) * f (((k : ℝ) + 1) * b)) := by
          field_simp
      _ ≤ ((Nat.totient b : ℝ) / b) * ∫ t in ((k : ℝ) * b)..(((k : ℝ) + 1) * b), f t := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle : (k : ℝ) * b ≤ ((k : ℝ) + 1) * b := by nlinarith
          rw [intervalIntegral.integral_of_le hle]
          have hsub : Ioc ((k : ℝ) * b) (((k : ℝ) + 1) * b) ⊆ Ioi 0 := by
            intro t ht
            exact lt_of_le_of_lt (by positivity) ht.1
          have hI : IntegrableOn f (Ioc ((k : ℝ) * b) (((k : ℝ) + 1) * b)) :=
            hint.mono_set hsub
          have hconst : ∫ _t in Ioc ((k : ℝ) * b) (((k : ℝ) + 1) * b), f (((k : ℝ) + 1) * b) =
              (b : ℝ) * f (((k : ℝ) + 1) * b) := by
            rw [setIntegral_const, smul_eq_mul]
            have : (volume (Ioc ((k : ℝ) * b) (((k : ℝ) + 1) * b))).toReal = b := by
              rw [Real.volume_Ioc]
              rw [ENNReal.toReal_ofReal (by nlinarith)]
              ring
            rw [Measure.real, this]
          rw [← hconst]
          refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) hI
            measurableSet_Ioc (fun t ht => ?_)
          have hpos : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht.1
          exact hanti hpos (lt_of_lt_of_le hpos ht.2) ht.2
  calc ∑ n ∈ S, f (n : ℝ)
      = ∑ k ∈ Finset.range J, ∑ n ∈ S.filter (fun n => g n = k), f (n : ℝ) := hfib
    _ ≤ ∑ k ∈ Finset.range J, ((Nat.totient b : ℝ) / b) *
          ∫ t in ((k : ℝ) * b)..(((k : ℝ) + 1) * b), f t := Finset.sum_le_sum hbound
    _ = ((Nat.totient b : ℝ) / b) * ∫ t in (((0 : ℕ) : ℝ) * b)..((J : ℝ) * b), f t := by
          rw [← Finset.mul_sum]
          congr 1
          have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
            (a := fun k : ℕ => (k : ℝ) * b) (n := J) (fun k _ => by
              have hle : (k : ℝ) * b ≤ (((k + 1 : ℕ) : ℝ)) * b := by push_cast; nlinarith
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
              refine hint.mono_set ?_
              intro t ht
              exact lt_of_le_of_lt (by positivity) ht.1)
          simpa [Nat.cast_add, Nat.cast_one] using this
    _ ≤ ((Nat.totient b : ℝ) / b) * ∫ t in Ioi (0 : ℝ), f t := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Nat.cast_zero, zero_mul, intervalIntegral.integral_of_le (by positivity)]
          refine setIntegral_mono_set hint ?_ ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t ht
          · exact Filter.Eventually.of_forall (fun t ht => ht.1)

end GppPhiG1SieveBlock
