/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.WindowCancellation
import GppVerify.RiemannHypothesis.IntervalEnclosure
import GppVerify.Upstream.DigammaVerticalBounds4
import Mathlib.Tactic

/-!
# Enclosures of `ρ̄` and the bracket for `t0`

Node enclosures of `rhoBar t = Re ψ(1/4 + i t/2) - log π` at rational `t`, from the
fourth-order digamma enclosure `Complex.re_digamma_mem_Icc4` at `M = 16`, interval
arithmetic for the logarithm, and the `π` enclosure from `Real.pi_gt_d6`/`pi_lt_d6`.
Also the bracket `628/100 ≤ t0 ≤ 629/100` for the zero `t0` of `ρ̄`, from the signs of
the enclosures at the endpoints and monotonicity.
-/

open Set GppPacketPairing GppWindowCancellation GppIvl

namespace GppRho

/-- Enclosure of `log π`. -/
def logPiI : Ivl :=
  ⟨(logI (3141592 / 1000000)).lo, (logI (3141593 / 1000000)).hi⟩

theorem mem_logPiI : Mem (Real.log Real.pi) logPiI := by
  have h1 := mem_logI (q := 3141592 / 1000000) (by norm_num) (by norm_num)
  have h2 := mem_logI (q := 3141593 / 1000000) (by norm_num) (by norm_num)
  constructor
  · refine le_trans h1.1 ?_
    refine Real.log_le_log (by positivity) ?_
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    linarith [Real.pi_gt_d6]
  · refine le_trans ?_ h2.2
    refine Real.log_le_log (by positivity) ?_
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    linarith [Real.pi_lt_d6]

/-- The fourth-order digamma approximant at `M = 16`, as an interval computation. -/
def rhoG4I (t : ℚ) : Ivl :=
  subI (addI (scaleI (1 / 2) (logI ((63 / 4) ^ 2 + (t / 2) ^ 2)))
      (constI (((63 / 4) ^ 2 - (t / 2) ^ 2)
        / (((63 / 4) ^ 2 + (t / 2) ^ 2) ^ 2) / 24)))
    (constI (∑ k ∈ Finset.range 16, (1 / 4 + k) / ((1 / 4 + k) ^ 2 + (t / 2) ^ 2)))

/-- Node enclosure of `rhoBar` at a rational point. -/
def rhoI (t : ℚ) : Ivl :=
  widenI (subI (rhoG4I t) logPiI) (1 / 1000000)

theorem mem_rhoI {t : ℚ} (ht : t ∈ Icc 0 (629 / 100)) :
    Mem (rhoBar t) (rhoI t) := by
  have hR : (1 / 2 : ℚ) ^ 20 ≤ (63 / 4) ^ 2 + (t / 2) ^ 2 := by
    nlinarith [ht.1, ht.2, sq_nonneg t]
  have hR2 : (63 / 4) ^ 2 + (t / 2) ^ 2 < 2 ^ 21 := by
    nlinarith [ht.1, ht.2, sq_nonneg t]
  have hG4 : Mem (Real.log ((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) / 2
        + ((63 / 4 : ℝ) ^ 2 - ((t : ℝ) / 2) ^ 2)
          / (((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) ^ 2) / 24
        - ∑ k ∈ Finset.range 16,
            (1 / 4 + k) / ((1 / 4 + k) ^ 2 + ((t : ℝ) / 2) ^ 2))
      (rhoG4I t) := by
    have h := mem_subI (mem_addI (mem_scaleI (1 / 2) (mem_logI hR hR2))
      (mem_constI (((63 / 4) ^ 2 - (t / 2) ^ 2)
        / (((63 / 4) ^ 2 + (t / 2) ^ 2) ^ 2) / 24)))
      (mem_constI (∑ k ∈ Finset.range 16,
        (1 / 4 + k) / ((1 / 4 + k) ^ 2 + (t / 2) ^ 2)))
    have heq : Real.log ((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) / 2
          + ((63 / 4 : ℝ) ^ 2 - ((t : ℝ) / 2) ^ 2)
            / (((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) ^ 2) / 24
          - ∑ k ∈ Finset.range 16,
              (1 / 4 + k) / ((1 / 4 + k) ^ 2 + ((t : ℝ) / 2) ^ 2)
        = ((1 / 2 : ℚ) : ℝ) * Real.log (((63 / 4) ^ 2 + (t / 2) ^ 2 : ℚ) : ℝ)
          + (((63 / 4) ^ 2 - (t / 2) ^ 2)
            / (((63 / 4) ^ 2 + (t / 2) ^ 2) ^ 2) / 24 : ℚ)
          - ((∑ k ∈ Finset.range 16,
              (1 / 4 + k) / ((1 / 4 + k) ^ 2 + (t / 2) ^ 2) : ℚ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact h
  have hdig := Complex.re_digamma_mem_Icc4 (a := 1 / 4) (by norm_num)
    ((t : ℝ) / 2) 16 (by norm_num)
  have hrho : rhoBar t
      = (Complex.digamma ⟨1 / 4, (t : ℝ) / 2⟩).re - Real.log Real.pi := by
    unfold rhoBar
    rw [GppArchimedeanFrequencySplit.zq_eq]
  refine mem_widenI (mem_subI hG4 mem_logPiI) ?_
  rw [hrho]
  have herr : |(Complex.digamma ⟨1 / 4, (t : ℝ) / 2⟩).re - Real.log Real.pi
        - (Real.log ((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) / 2
          + ((63 / 4 : ℝ) ^ 2 - ((t : ℝ) / 2) ^ 2)
            / (((63 / 4 : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 2) ^ 2) / 24
          - ∑ k ∈ Finset.range 16,
              (1 / 4 + k) / ((1 / 4 + k) ^ 2 + ((t : ℝ) / 2) ^ 2)
          - Real.log Real.pi)|
      ≤ 1 / (32 * (63 / 4 : ℝ) ^ 4) := by
    refine le_trans (le_of_eq ?_) (le_trans hdig (by norm_num))
    congr 1
    have h63 : (63 / 4 : ℝ) = 1 / 4 + 16 - 1 / 2 := by norm_num
    rw [h63]
    ring
  refine le_trans herr (by norm_num)

theorem rhoBar_628_neg : rhoBar (628 / 100) < 0 := by
  have h := mem_rhoI (t := 628 / 100) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_le_of_lt h.2 ?_
  have hdec : (rhoI (628 / 100)).hi < 0 := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((rhoI (628 / 100)).hi : ℝ) < ((0 : ℚ) : ℝ))

theorem rhoBar_629_pos : 0 < rhoBar (629 / 100) := by
  have h := mem_rhoI (t := 629 / 100) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_lt_of_le ?_ h.1
  have hdec : 0 < (rhoI (629 / 100)).lo := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((0 : ℚ) : ℝ) < ((rhoI (629 / 100)).lo : ℝ))

theorem rhoBar_629_le : rhoBar (629 / 100) ≤ 1 / 10000 := by
  have h := mem_rhoI (t := 629 / 100) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine le_trans h.2 ?_
  have hdec : (rhoI (629 / 100)).hi ≤ 1 / 10000 := by decide +kernel
  simpa using (Rat.cast_le.mpr hdec : ((rhoI (629 / 100)).hi : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ))

theorem t0_mem_Icc : t0 ∈ Icc (628 / 100) (629 / 100) := by
  constructor
  · by_contra h
    push_neg at h
    have hge : 0 ≤ rhoBar (628 / 100) :=
      rhoBar_nonneg_of_ge (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 628 / 100)]
        exact h.le)
    linarith [rhoBar_628_neg]
  · by_contra h
    push_neg at h
    have hneg : rhoBar (629 / 100) < 0 :=
      rhoBar_neg_of_lt (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 629 / 100)]
        exact h)
    linarith [rhoBar_629_pos]

/-- `|rhoBar t| ≤ 27/5` on `[0, 629/100]`, from monotonicity and the endpoint
enclosures. -/
theorem abs_rhoBar_le {t : ℝ} (ht : t ∈ Icc 0 (629 / 100)) :
    |rhoBar t| ≤ 27 / 5 := by
  have hmono := rhoBar_monotoneOn
  have h0 : rhoBar 0 ≥ -27 / 5 := by
    have h := mem_rhoI (t := 0) (by norm_num [Set.mem_Icc])
    have hdec : -27 / 5 ≤ (rhoI 0).lo := by decide +kernel
    have hcast : (-27 / 5 : ℝ) ≤ (rhoI 0).lo := by exact_mod_cast hdec
    have hrho0 : rhoBar ((0 : ℚ) : ℝ) = rhoBar 0 := by norm_num
    rw [hrho0] at h
    linarith [h.1]
  have htop : rhoBar t ≤ 1 / 10000 :=
    le_trans (hmono ht.1 (by norm_num) ht.2) rhoBar_629_le
  have hbot : -27 / 5 ≤ rhoBar t :=
    le_trans h0 (hmono (by norm_num) ht.1 ht.1)
  rw [abs_le]
  constructor <;> linarith

end GppRho

#print axioms GppRho.mem_rhoI
#print axioms GppRho.t0_mem_Icc
