/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.HatDerivatives
import GppVerify.RiemannHypothesis.RhoBarDerivatives
import Mathlib.Tactic

/-!
# The crossing bracket for Flint's `C(a)`

`g a t = flintHat a t * rhoBar t` with Leibniz derivative chain `gDeriv a j t` and
`|gDeriv a 4 t| ≤ 635` on the window. Composite Simpson with 200 panels on
`[0, 629/100]` encloses `∫₀^{629/100} g a`; the tail `[t0, 629/100]` contributes at
most `1/1000000`. Hence `Mem (flintC a) (cI a)`, and kernel evaluation gives the signs
`C(247/400) < 0 < C(99/160)` — Flint's bracket `[0.6175, 0.61875]` — and the coarse
signs `C(3/5) < 0 < C(13/20)`.
-/

open Set MeasureTheory intervalIntegral GppWindowCrossing GppIvl GppMoments GppHat
  GppRho GppHatDeriv GppRhoDeriv GppSimpson GppPacketPairing GppWindowCancellation

namespace GppCrossing

/-- Leibniz derivative chain of `g a t = flintHat a t * rhoBar t`. -/
noncomputable def gDeriv (a : ℝ) : ℕ → ℝ → ℝ
  | 0, t => hatDeriv a 0 t * rhoDeriv 0 t
  | 1, t => hatDeriv a 1 t * rhoDeriv 0 t + hatDeriv a 0 t * rhoDeriv 1 t
  | 2, t => hatDeriv a 2 t * rhoDeriv 0 t + 2 * (hatDeriv a 1 t * rhoDeriv 1 t)
      + hatDeriv a 0 t * rhoDeriv 2 t
  | 3, t => hatDeriv a 3 t * rhoDeriv 0 t + 3 * (hatDeriv a 2 t * rhoDeriv 1 t)
      + 3 * (hatDeriv a 1 t * rhoDeriv 2 t) + hatDeriv a 0 t * rhoDeriv 3 t
  | 4, t => hatDeriv a 4 t * rhoDeriv 0 t + 4 * (hatDeriv a 3 t * rhoDeriv 1 t)
      + 6 * (hatDeriv a 2 t * rhoDeriv 2 t) + 4 * (hatDeriv a 1 t * rhoDeriv 3 t)
      + hatDeriv a 0 t * rhoDeriv 4 t
  | _ + 5, _ => 0

theorem hasDerivAt_gDeriv {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 3) (t : ℝ) :
    HasDerivAt (gDeriv a j) (gDeriv a (j + 1) t) t := by
  have hh : ∀ i ≤ 3, HasDerivAt (hatDeriv a i) (hatDeriv a (i + 1) t) t :=
    fun i hi => hasDerivAt_hatDeriv ha hi t
  have hr : ∀ i ≤ 3, HasDerivAt (rhoDeriv i) (rhoDeriv (i + 1) t) t :=
    fun i hi => hasDerivAt_rhoDeriv hi t
  interval_cases j
  · have h := (hh 0 (by norm_num)).mul (hr 0 (by norm_num))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [gDeriv]
    · simp only [gDeriv]
  · have h := ((hh 1 (by norm_num)).mul (hr 0 (by norm_num))).add
      ((hh 0 (by norm_num)).mul (hr 1 (by norm_num)))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [gDeriv]
    · simp only [gDeriv]
      ring
  · have h := (((hh 2 (by norm_num)).mul (hr 0 (by norm_num))).add
      (((hh 1 (by norm_num)).mul (hr 1 (by norm_num))).const_mul 2)).add
      ((hh 0 (by norm_num)).mul (hr 2 (by norm_num)))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [gDeriv]
    · simp only [gDeriv]
      ring
  · have h := ((((hh 3 (by norm_num)).mul (hr 0 (by norm_num))).add
      (((hh 2 (by norm_num)).mul (hr 1 (by norm_num))).const_mul 3)).add
      (((hh 1 (by norm_num)).mul (hr 2 (by norm_num))).const_mul 3)).add
      ((hh 0 (by norm_num)).mul (hr 3 (by norm_num)))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp [gDeriv]
    · simp only [gDeriv]
      ring

theorem abs_gDeriv_four_le {a : ℝ} (ha : a ∈ Icc (3 / 5) (13 / 20))
    {t : ℝ} (ht : t ∈ Icc 0 (629 / 100)) : |gDeriv a 4 t| ≤ 635 := by
  have hh : ∀ j ≤ 4, |hatDeriv a j t| ≤ hatBound j :=
    fun j hj => abs_hatDeriv_le ha hj t
  have hr0 : |rhoDeriv 0 t| ≤ rhoBound 0 := by
    simp only [rhoDeriv, rhoBound]
    exact abs_rhoBar_le ht
  have hr : ∀ j, 1 ≤ j → j ≤ 4 → |rhoDeriv j t| ≤ rhoBound j :=
    fun j hj1 hj4 => abs_rhoDeriv_le hj1 hj4 t
  have hterm : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → i + j = 4 →
      |hatDeriv a i t * rhoDeriv j t| ≤ hatBound i * rhoBound j := by
    intro i j hi hj _
    rw [abs_mul]
    refine mul_le_mul (hh i hi) ?_ (abs_nonneg _) ?_
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hr0
      · exact hr j hjpos hj
    · unfold hatBound
      positivity
  have h40 := hterm 4 0 (by norm_num) (by norm_num) (by norm_num)
  have h31 : |4 * (hatDeriv a 3 t * rhoDeriv 1 t)| ≤ 4 * (hatBound 3 * rhoBound 1) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left
      (hterm 3 1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have h22 : |6 * (hatDeriv a 2 t * rhoDeriv 2 t)| ≤ 6 * (hatBound 2 * rhoBound 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    exact mul_le_mul_of_nonneg_left
      (hterm 2 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have h13 : |4 * (hatDeriv a 1 t * rhoDeriv 3 t)| ≤ 4 * (hatBound 1 * rhoBound 3) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left
      (hterm 1 3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have h04 := hterm 0 4 (by norm_num) (by norm_num) (by norm_num)
  simp only [gDeriv]
  calc |hatDeriv a 4 t * rhoDeriv 0 t + 4 * (hatDeriv a 3 t * rhoDeriv 1 t)
        + 6 * (hatDeriv a 2 t * rhoDeriv 2 t) + 4 * (hatDeriv a 1 t * rhoDeriv 3 t)
        + hatDeriv a 0 t * rhoDeriv 4 t|
      ≤ hatBound 4 * rhoBound 0 + 4 * (hatBound 3 * rhoBound 1)
        + 6 * (hatBound 2 * rhoBound 2) + 4 * (hatBound 1 * rhoBound 3)
        + hatBound 0 * rhoBound 4 := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ h04)
        refine le_trans (abs_add_le _ _) (add_le_add ?_ h13)
        refine le_trans (abs_add_le _ _) (add_le_add ?_ h22)
        exact le_trans (abs_add_le _ _) (add_le_add h40 h31)
    _ ≤ 635 := by norm_num [hatBound, rhoBound]

/-- Simpson enclosure of `∫₀^{629/100} g a`. -/
def gSimpsonI (a : ℚ) : Ivl :=
  scaleI (629 / 20000 / 6) (sumI ((simpsonNodes 0 (629 / 20000) 200).map fun p =>
    scaleI p.2 (mulI (hatI a p.1) (rhoI p.1))))

/-- Enclosure of `π`. -/
def piI : Ivl := ⟨3141592 / 1000000, 3141593 / 1000000⟩

theorem mem_piI : Mem Real.pi piI := by
  constructor
  · show ((3141592 / 1000000 : ℚ) : ℝ) ≤ Real.pi
    push_cast
    norm_num
    linarith [Real.pi_gt_d6]
  · show Real.pi ≤ ((3141593 / 1000000 : ℚ) : ℝ)
    push_cast
    norm_num
    linarith [Real.pi_lt_d6]

/-- Enclosure of `flintC a`. -/
def cI (a : ℚ) : Ivl :=
  addI (poleI a) (divI (widenI (gSimpsonI a) (7 / 1000000)) piI)

theorem mem_gSimpsonI {a : ℚ} (ha : a ∈ Icc (3 / 5) (13 / 20)) :
    Mem (((629 / 20000 / 6 : ℚ) : ℝ) * ((simpsonNodes 0 (629 / 20000) 200).map
        fun p => (p.2 : ℝ) * (flintHat a p.1 * rhoBar p.1)).sum)
      (gSimpsonI a) := by
  refine mem_scaleI _ (mem_sumI (forall₂_map_of_forall fun p hp => ?_))
  have hnodes := simpsonNodes_mem (by norm_num : (0 : ℚ) ≤ 629 / 20000) hp
  have hpI : p.1 ∈ Icc (0 : ℚ) (629 / 100) := by
    constructor
    · simpa using hnodes.1
    · refine le_trans hnodes.2 ?_
      norm_num
  exact mem_scaleI p.2 (mem_mulI (mem_hatI ha hpI) (mem_rhoI hpI))

theorem mem_cI {a : ℚ} (ha : a ∈ Icc (3 / 5) (13 / 20)) :
    Mem (flintC a) (cI a) := by
  have haR : (0 : ℝ) < a := by
    have h1 : (3 / 5 : ℚ) ≤ a := ha.1
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 3 / 5) h1
  have haIcc : (a : ℝ) ∈ Icc (3 / 5) (13 / 20) := by
    constructor
    · have h2 : ((3 / 5 : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
      norm_num at h2
      exact h2
    · have h2 : (a : ℝ) ≤ ((13 / 20 : ℚ) : ℝ) := by exact_mod_cast ha.2
      norm_num at h2
      exact h2
  -- Simpson error on [0, 629/100]
  have hsimpson := simpson_composite_error_le (f := gDeriv a 0) (f₁ := gDeriv a 1)
    (f₂ := gDeriv a 2) (f₃ := gDeriv a 3) (f₄ := gDeriv a 4)
    (a := 0) (w := 629 / 20000) (M := 635) (by norm_num) 200
    (fun x _ => hasDerivAt_gDeriv haR (by norm_num) x)
    (fun x _ => hasDerivAt_gDeriv haR (by norm_num) x)
    (fun x _ => hasDerivAt_gDeriv haR (by norm_num) x)
    (fun x _ => hasDerivAt_gDeriv haR (by norm_num) x)
    (fun x hx => abs_gDeriv_four_le haIcc ⟨hx.1, by
      have h2 : x ≤ 0 + 200 * (629 / 20000 : ℝ) := hx.2
      norm_num at h2
      exact h2⟩)
  have hmem := mem_gSimpsonI ha
  rw [simpson_list_sum (fun t => flintHat a t * rhoBar t)] at hmem
  have herr_simpson : |(∫ t in (0 : ℝ)..(629 / 100), gDeriv a 0 t)
        - ((629 / 20000 / 6 : ℚ) : ℝ) * ∑ i ∈ Finset.range 200,
            (flintHat a (0 + (i : ℚ) * (629 / 20000))
                * rhoBar (0 + (i : ℚ) * (629 / 20000))
              + 4 * (flintHat a (0 + (i : ℚ) * (629 / 20000) + (629 / 20000) / 2)
                * rhoBar (0 + (i : ℚ) * (629 / 20000) + (629 / 20000) / 2))
              + flintHat a (0 + ((i + 1 : ℕ) : ℚ) * (629 / 20000))
                * rhoBar (0 + ((i + 1 : ℕ) : ℚ) * (629 / 20000)))|
      ≤ 6 / 1000000 := by
    refine le_trans ?_ (by norm_num : 200 * 635 * (629 / 20000 : ℝ) ^ 5 / 720
      ≤ 6 / 1000000)
    convert hsimpson using 2
    · congr 1
      · norm_num
      · congr 1
        · norm_num
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [gDeriv, hatDeriv_zero, rhoDeriv]
          push_cast
          ring
  -- tail [t0, 629/100]
  have ht0 := t0_mem_Icc
  have htail : |∫ t in t0..(629 / 100), gDeriv a 0 t| ≤ 1 / 1000000 := by
    have h := norm_integral_le_of_norm_le_const (a := t0) (b := 629 / 100)
      (C := hatBound 0 / 10000) (f := gDeriv a 0) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith [ht0.2] : t0 ≤ 629 / 100)] at ht
        have htIcc : t ∈ Icc 0 (629 / 100) := ⟨le_trans (by linarith [ht0.1]) ht.1.le,
          ht.2⟩
        simp only [gDeriv, hatDeriv_zero, rhoDeriv]
        rw [Real.norm_eq_abs, abs_mul]
        have hhat : |flintHat a t| ≤ hatBound 0 := by
          rw [← hatDeriv_zero]
          exact abs_hatDeriv_le haIcc (by norm_num) t
        have hrho : |rhoBar t| ≤ 1 / 10000 := by
          have hnn : 0 ≤ rhoBar t :=
            rhoBar_nonneg_of_ge (by
              rw [abs_of_nonneg htIcc.1]
              exact ht.1.le)
          have hle : rhoBar t ≤ 1 / 10000 :=
            le_trans (rhoBar_monotoneOn htIcc.1 (by norm_num) htIcc.2) rhoBar_629_le
          rw [abs_of_nonneg hnn]
          exact hle
        calc |flintHat a t| * |rhoBar t| ≤ hatBound 0 * (1 / 10000) :=
              mul_le_mul hhat hrho (abs_nonneg _) (by
                unfold hatBound
                positivity)
          _ = hatBound 0 / 10000 := by ring)
    rw [Real.norm_eq_abs] at h
    refine le_trans h ?_
    have hlen : 629 / 100 - t0 ≤ 1 / 100 := by linarith [ht0.1]
    have hC : (0 : ℝ) ≤ hatBound 0 / 10000 := by
      unfold hatBound
      positivity
    rw [abs_of_nonneg (by linarith [ht0.2] : (0:ℝ) ≤ 629 / 100 - t0)]
    calc hatBound 0 / 10000 * (629 / 100 - t0)
        ≤ hatBound 0 / 10000 * (1 / 100) :=
          mul_le_mul_of_nonneg_left hlen hC
      _ ≤ 1 / 1000000 := by
          unfold hatBound
          norm_num
  -- assemble
  have harch : Mem (∫ t in (0 : ℝ)..t0, gDeriv a 0 t)
      (widenI (gSimpsonI a) (7 / 1000000)) := by
    refine mem_widenI hmem ?_
    have hsplit : (∫ t in (0 : ℝ)..t0, gDeriv a 0 t)
        = (∫ t in (0 : ℝ)..(629 / 100), gDeriv a 0 t)
          - ∫ t in t0..(629 / 100), gDeriv a 0 t := by
      rw [← integral_add_adjacent_intervals
        (f := gDeriv a 0) (a := 0) (b := t0) (c := 629 / 100) ?_ ?_]
      · ring
      · exact ContinuousOn.intervalIntegrable
          (fun t _ => (hasDerivAt_gDeriv (j := 0) haR (by norm_num)
            t).continuousAt.continuousWithinAt)
      · exact ContinuousOn.intervalIntegrable
          (fun t _ => (hasDerivAt_gDeriv (j := 0) haR (by norm_num)
            t).continuousAt.continuousWithinAt)
    rw [hsplit]
    have h1 := abs_le.mp herr_simpson
    have h2 := abs_le.mp htail
    rw [abs_le]
    push_cast at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hflintC : flintC a = GppArithmeticReflection.poleTerm (flintBump a)
      + (∫ t in (0 : ℝ)..t0, gDeriv a 0 t) / Real.pi := by
    have hInt : (∫ t in Icc (0 : ℝ) t0, flintHat a t * rhoBar t)
        = ∫ t in (0 : ℝ)..t0, gDeriv a 0 t := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le t0_pos.le]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [gDeriv, hatDeriv_zero, rhoDeriv]
    unfold flintC flintArchNeg
    rw [hInt, div_eq_inv_mul]
    congr 1
    rw [div_eq_inv_mul]
    ring
  rw [hflintC]
  exact mem_addI (mem_poleI ha) (mem_divI harch mem_piI (by unfold piI; norm_num))

set_option maxHeartbeats 0 in
theorem flintC_247_neg : flintC (247 / 400) < 0 := by
  have h := mem_cI (a := 247 / 400) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_le_of_lt h.2 ?_
  have hdec : (cI (247 / 400)).hi < 0 := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((cI (247 / 400)).hi : ℝ) < ((0 : ℚ) : ℝ))

set_option maxHeartbeats 0 in
theorem flintC_99_pos : 0 < flintC (99 / 160) := by
  have h := mem_cI (a := 99 / 160) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_lt_of_le ?_ h.1
  have hdec : 0 < (cI (99 / 160)).lo := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((0 : ℚ) : ℝ) < ((cI (99 / 160)).lo : ℝ))

/-- Flint's crossing bracket: `C` has a zero in `(247/400, 99/160) = (0.6175, 0.61875)`. -/
theorem exists_crossing_bracket :
    ∃ a ∈ Ioo (247 / 400 : ℝ) (99 / 160), flintC a = 0 :=
  exists_crossing (by norm_num) (by norm_num) flintC_247_neg flintC_99_pos

set_option maxHeartbeats 0 in
theorem flintC_35_neg : flintC (3 / 5) < 0 := by
  have h := mem_cI (a := 3 / 5) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_le_of_lt h.2 ?_
  have hdec : (cI (3 / 5)).hi < 0 := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((cI (3 / 5)).hi : ℝ) < ((0 : ℚ) : ℝ))

set_option maxHeartbeats 0 in
theorem flintC_1320_pos : 0 < flintC (13 / 20) := by
  have h := mem_cI (a := 13 / 20) (by norm_num [Set.mem_Icc])
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  refine lt_of_lt_of_le ?_ h.1
  have hdec : 0 < (cI (13 / 20)).lo := by decide +kernel
  simpa using (Rat.cast_lt.mpr hdec : ((0 : ℚ) : ℝ) < ((cI (13 / 20)).lo : ℝ))

theorem exists_crossing_coarse :
    ∃ a ∈ Ioo (3 / 5 : ℝ) (13 / 20), flintC a = 0 :=
  exists_crossing (by norm_num) (by norm_num) flintC_35_neg flintC_1320_pos

end GppCrossing

#print axioms GppCrossing.exists_crossing_bracket
#print axioms GppCrossing.mem_cI
