/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import GppVerify.RiemannHypothesis.BumpDerivativeBounds
import GppVerify.RiemannHypothesis.IntervalEnclosure
import GppVerify.RiemannHypothesis.SimpsonQuadrature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Moment enclosures for Flint's bump

Certified enclosures of the moments `μ_{2k} = ∫₋₁¹ bumpProfile u * u ^ (2k) du` for
`k ≤ 9`, by composite Simpson on `[0, 1/2]` (80 panels) and `[1/2, 63/64]` (160 panels)
with the fourth-derivative bounds of `BumpDerivativeBounds`, plus a tail bound on
`[63/64, 1]`. The computed enclosures are banked as literal intervals `momentLit k` so
downstream kernel computations do not re-evaluate the Simpson sums.
-/

open Set MeasureTheory intervalIntegral GppWindowCrossing GppIvl GppBump GppSimpson

namespace GppMoments

/-- The moment `μ_{2k}` of the bump. -/
noncomputable def moment (k : ℕ) : ℝ :=
  ∫ u in (-1)..1, bumpProfile u * u ^ (2 * k)

/-- Simpson nodes with weights, as rational pairs. -/
def simpsonNodes (a w : ℚ) (N : ℕ) : List (ℚ × ℚ) :=
  (List.range N).flatMap fun i : ℕ =>
    [(a + (i : ℚ) * w, 1), (a + (i : ℚ) * w + w / 2, 4),
      (a + ((i + 1 : ℕ) : ℚ) * w, 1)]

/-- The Simpson sum for the moment integrand, as an interval computation. -/
def momentSimpsonI (a w : ℚ) (N k : ℕ) : Ivl :=
  scaleI (w / 6) (sumI ((simpsonNodes a w N).map fun p =>
    scaleI p.2 (mulI (expI (-1 / (1 - p.1 ^ 2))) (constI (p.1 ^ (2 * k))))))

/-- Simpson error bound on `[0, 1/2]`, 80 panels, per `k`. -/
def errHalfRat : ℕ → ℚ
  | 0 => 49 / 200000000000
  | 1 => 449 / 1000000000000
  | 2 => 189 / 200000000000
  | 3 => 421 / 200000000000
  | 4 => 2263 / 500000000000
  | 5 => 9029 / 1000000000000
  | 6 => 2083 / 125000000000
  | 7 => 5741 / 200000000000
  | 8 => 46653 / 1000000000000
  | 9 => 14447 / 200000000000
  | _ + 10 => 0

/-- Simpson error bound on `[1/2, 63/64]`, 160 panels, per `k`. -/
def errRightRat : ℕ → ℚ
  | 0 => 14501 / 1000000000000
  | 1 => 15501 / 1000000000000
  | 2 => 4147 / 250000000000
  | 3 => 17791 / 1000000000000
  | 4 => 19147 / 1000000000000
  | 5 => 20709 / 1000000000000
  | 6 => 11269 / 500000000000
  | 7 => 24711 / 1000000000000
  | 8 => 13657 / 500000000000
  | 9 => 15223 / 500000000000
  | _ + 10 => 0

/-- The computed moment enclosure: twice the sum of the two Simpson enclosures and the
tail interval. -/
def momentI (k : ℕ) : Ivl :=
  scaleI 2 (addI (addI (widenI (momentSimpsonI 0 (1 / 160) 80 k) (errHalfRat k))
    (widenI (momentSimpsonI (1 / 2) (31 / 10240) 160 k) (errRightRat k)))
    ⟨-1 / (64 * 10 ^ 13), 1 / (64 * 10 ^ 13)⟩)

/-- The banked literal moment enclosures. -/
def momentLit : ℕ → Ivl
  | 0 => ⟨443993766676 / 10 ^ 12, 443993865661 / 10 ^ 12⟩
  | 1 => ⟨70201424852 / 10 ^ 12, 70201528653 / 10 ^ 12⟩
  | 2 => ⟨23523544505 / 10 ^ 12, 23523654638 / 10 ^ 12⟩
  | 3 => ⟨10239763721 / 10 ^ 12, 10239883306 / 10 ^ 12⟩
  | 4 => ⟨5135396916 / 10 ^ 12, 5135531609 / 10 ^ 12⟩
  | 5 => ⟨2820876946 / 10 ^ 12, 2821035899 / 10 ^ 12⟩
  | 6 => ⟨1652499733 / 10 ^ 12, 1652696542 / 10 ^ 12⟩
  | 7 => ⟨1016021648 / 10 ^ 12, 1016275313 / 10 ^ 12⟩
  | 8 => ⟨648830629 / 10 ^ 12, 649166498 / 10 ^ 12⟩
  | 9 => ⟨427233641 / 10 ^ 12, 427684366 / 10 ^ 12⟩
  | _ + 10 => ⟨0, 0⟩

theorem errHalf_bound {k : ℕ} (hk : k ≤ 9) :
    80 * momentBoundHalf k * (1 / 160) ^ 5 / 720 ≤ errHalfRat k := by
  interval_cases k <;> norm_num [momentBoundHalf, bumpBoundHalf, errHalfRat,
    Nat.descFactorial]

theorem errRight_bound {k : ℕ} (hk : k ≤ 9) :
    160 * momentBound k * (31 / 10240) ^ 5 / 720 ≤ errRightRat k := by
  interval_cases k <;> norm_num [momentBound, bumpBound, errRightRat, Nat.descFactorial]

/-- The node list sum is the composite Simpson sum. -/
theorem simpson_list_sum (f : ℝ → ℝ) (a w : ℚ) (N : ℕ) :
    ((simpsonNodes a w N).map fun p => (p.2 : ℝ) * f p.1).sum
      = ∑ i ∈ Finset.range N,
          (f (a + i * w) + 4 * f (a + i * w + w / 2) + f (a + (i + 1) * w)) := by
  induction N with
  | zero => simp [simpsonNodes]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hlist : simpsonNodes a w (N + 1)
        = simpsonNodes a w N
          ++ [(a + N * w, 1), (a + N * w + w / 2, 4), (a + (N + 1) * w, 1)] := by
      simp [simpsonNodes, List.range_succ, List.flatMap_append]
    rw [hlist, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring

theorem forall₂_map_of_forall {α : Type} {g : α → ℝ} {h : α → Ivl} {l : List α}
    (H : ∀ x ∈ l, Mem (g x) (h x)) : List.Forall₂ Mem (l.map g) (l.map h) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons (H x (by simp))
      (ih fun y hy => H y (List.mem_cons_of_mem x hy))

/-- Every Simpson node lies in `[a, a + N * w]`. -/
theorem simpsonNodes_mem {a w : ℚ} (hw : 0 ≤ w) {N : ℕ} {p : ℚ × ℚ}
    (hp : p ∈ simpsonNodes a w N) : a ≤ p.1 ∧ p.1 ≤ a + N * w := by
  simp only [simpsonNodes, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨i, hi, hp⟩ := hp
  have hiR : (i : ℚ) ≤ N := by exact_mod_cast hi.le
  have hi1 : (i : ℚ) + 1 ≤ N := by exact_mod_cast hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> constructor <;> dsimp only <;>
    push_cast only [Nat.cast_add, Nat.cast_one] <;> nlinarith [hw, hiR, hi1, mul_nonneg hw (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_right hiR hw, mul_le_mul_of_nonneg_right hi1 hw]

/-- The interval Simpson computation encloses the Simpson sum. -/
theorem mem_momentSimpsonI {a w : ℚ} {N k : ℕ}
    (hnodes : ∀ p ∈ simpsonNodes a w N, p.1 ∈ Icc (0 : ℚ) (63 / 64)) :
    Mem (((w / 6 : ℚ) : ℝ) * ((simpsonNodes a w N).map
        fun p => (p.2 : ℝ) * (bumpProfile p.1 * (p.1 : ℝ) ^ (2 * k))).sum)
      (momentSimpsonI a w N k) := by
  refine mem_scaleI _ (mem_sumI (forall₂_map_of_forall fun p hp => ?_))
  have hpI := hnodes p hp
  have hp1 : |(p.1 : ℝ)| < 1 := by
    rw [abs_of_nonneg (by exact_mod_cast hpI.1)]
    have : (p.1 : ℝ) ≤ 63 / 64 := by
      simpa using (Rat.cast_le.mpr hpI.2 : ((p.1 : ℚ) : ℝ) ≤ ((63 / 64 : ℚ) : ℝ))
    linarith
  have hphi : bumpProfile p.1 = Real.exp (-1 / (1 - (p.1 : ℝ) ^ 2)) :=
    bumpProfile_apply_of_abs_lt hp1
  have hq : (-1 / (1 - p.1 ^ 2) : ℚ) ≤ 30 := by
    have hpos : (0 : ℚ) < 1 - p.1 ^ 2 := by
      have h2 : p.1 ^ 2 ≤ (63 / 64 : ℚ) ^ 2 := pow_le_pow_left₀ hpI.1 hpI.2 2
      norm_num at h2
      linarith
    have : (-1 / (1 - p.1 ^ 2) : ℚ) ≤ 0 := by
      rw [div_nonpos_iff]
      exact Or.inr ⟨by norm_num, hpos.le⟩
    linarith
  have h := mem_scaleI p.2 (mem_mulI (mem_expI hq) (mem_constI (p.1 ^ (2 * k))))
  have heq : (p.2 : ℝ) * (bumpProfile p.1 * (p.1 : ℝ) ^ (2 * k))
      = (p.2 : ℝ) * (Real.exp ((-1 / (1 - p.1 ^ 2) : ℚ) : ℝ)
          * ((p.1 ^ (2 * k) : ℚ) : ℝ)) := by
    rw [hphi]
    push_cast
    ring
  rw [heq]
  exact h

/-- The bump is at most `1 / 10 ^ 13` on `[63/64, 1]`. -/
theorem bumpProfile_le_tail {u : ℝ} (hu : u ∈ Icc (63 / 64) 1) :
    bumpProfile u ≤ 1 / 10 ^ 13 := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [bumpProfile_eq_zero_of_abs_ge (by norm_num)]
    positivity
  · have huabs : |u| < 1 := by
      rw [abs_of_nonneg (by linarith [hu.1])]
      exact hu1
    rw [GppBump.bumpProfile_eq_exp huabs]
    have hpos : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [hu.1, hu1]
    have hs : (32 : ℝ) ≤ (1 - u ^ 2)⁻¹ := by
      have hle : 1 - u ^ 2 ≤ 1 / 32 := by nlinarith [hu.1, hu.2]
      calc (32 : ℝ) = (1 / 32)⁻¹ := by norm_num
        _ ≤ (1 - u ^ 2)⁻¹ := inv_anti₀ hpos hle
    have hexp1 : Real.exp (-1) ≤ 10 / 27 := by
      have h0 : bumpProfile 0 ≤ 10 / 27 := GppBump.bumpProfile_le 0
      rw [bumpProfile_apply_of_abs_lt (by norm_num : |(0 : ℝ)| < 1),
        show (-1 / (1 - (0 : ℝ) ^ 2)) = -1 by norm_num] at h0
      exact h0
    calc Real.exp (-(1 - u ^ 2)⁻¹) ≤ Real.exp (-32) :=
          Real.exp_le_exp.mpr (by linarith [hs])
      _ = (Real.exp (-1)) ^ 32 := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
      _ ≤ (10 / 27) ^ 32 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 32
      _ ≤ 1 / 10 ^ 13 := by norm_num

theorem abs_tail_le (k : ℕ) :
    |∫ u in (63 / 64)..1, bumpProfile u * u ^ (2 * k)| ≤ 1 / (64 * 10 ^ 13) := by
  have h := norm_integral_le_of_norm_le_const (a := 63 / 64) (b := 1)
    (C := 1 / 10 ^ 13) (f := fun u => bumpProfile u * u ^ (2 * k)) (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (63 / 64 : ℝ) ≤ 1)] at hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpProfile_nonneg u),
        abs_of_nonneg (pow_nonneg (by linarith [hu.1]) _)]
      calc bumpProfile u * u ^ (2 * k) ≤ (1 / 10 ^ 13) * 1 := by
            refine mul_le_mul (bumpProfile_le_tail ⟨hu.1.le, hu.2⟩)
              (pow_le_one₀ (by linarith [hu.1]) hu.2) (pow_nonneg (by linarith [hu.1]) _) (by norm_num)
        _ = 1 / 10 ^ 13 := mul_one _)
  rw [Real.norm_eq_abs] at h
  refine le_trans h (le_of_eq ?_)
  norm_num

/-- The moment integrand derivative chain on the Simpson intervals. -/
theorem moment_chain {k j : ℕ} (hj : j ≤ 3) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 63 / 64) :
    ∀ x ∈ Icc a b, HasDerivAt (bumpMomentDeriv k j) (bumpMomentDeriv k (j + 1) x) x :=
  fun x hx => hasDerivAt_bumpMomentDeriv hj ⟨le_trans ha hx.1, le_trans hx.2 hb⟩

/-- One Simpson half of the moment enclosure. -/
theorem mem_moment_half {k : ℕ} (hk : k ≤ 9) :
    Mem (∫ u in (0 : ℝ)..(1 / 2), bumpProfile u * u ^ (2 * k))
      (widenI (momentSimpsonI 0 (1 / 160) 80 k) (errHalfRat k)) := by
  have hnodes : ∀ p ∈ simpsonNodes 0 (1 / 160) 80, p.1 ∈ Icc (0 : ℚ) (63 / 64) := by
    intro p hp
    have h := simpsonNodes_mem (by norm_num : (0 : ℚ) ≤ 1 / 160) hp
    constructor
    · simpa using h.1
    · refine le_trans h.2 ?_
      norm_num
  have hmem := mem_momentSimpsonI (k := k) hnodes
  rw [simpson_list_sum (fun u => bumpProfile u * u ^ (2 * k))] at hmem
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero]
    at hmem
  have hsimpson := simpson_composite_error_le (f := bumpMomentDeriv k 0)
    (f₁ := bumpMomentDeriv k 1) (f₂ := bumpMomentDeriv k 2) (f₃ := bumpMomentDeriv k 3)
    (f₄ := bumpMomentDeriv k 4) (a := 0) (w := 1 / 160) (M := momentBoundHalf k)
    (by norm_num) 80
    (moment_chain (a := 0) (b := 0 + 80 * (1 / 160)) (by norm_num) le_rfl (by norm_num))
    (moment_chain (a := 0) (b := 0 + 80 * (1 / 160)) (by norm_num) le_rfl (by norm_num))
    (moment_chain (a := 0) (b := 0 + 80 * (1 / 160)) (by norm_num) le_rfl (by norm_num))
    (moment_chain (a := 0) (b := 0 + 80 * (1 / 160)) (by norm_num) le_rfl (by norm_num))
    (fun x hx => abs_bumpMomentDeriv_four_le_half ⟨hx.1, by
      have : x ≤ 0 + 80 * (1 / 160 : ℝ) := hx.2
      norm_num at this
      exact this⟩)
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero]
    at hsimpson
  refine mem_widenI hmem ?_
  have herr : |(∫ u in (0 : ℝ)..(1 / 2), bumpProfile u * u ^ (2 * k))
        - (1 / 160 / 6 : ℝ) * ∑ i ∈ Finset.range 80,
            (bumpProfile (0 + i * (1 / 160 : ℚ)) * (0 + i * (1 / 160 : ℚ) : ℝ) ^ (2 * k)
              + 4 * (bumpProfile (0 + i * (1 / 160 : ℚ) + (1 / 160 : ℚ) / 2)
                * (0 + i * (1 / 160 : ℚ) + (1 / 160 : ℚ) / 2 : ℝ) ^ (2 * k))
              + bumpProfile (0 + (i + 1) * (1 / 160 : ℚ))
                * (0 + (i + 1) * (1 / 160 : ℚ) : ℝ) ^ (2 * k))|
      ≤ errHalfRat k := by
    refine le_trans ?_ (errHalf_bound hk)
    have heq : (∫ u in (0 : ℝ)..(1 / 2), bumpProfile u * u ^ (2 * k))
          - (1 / 160 / 6 : ℝ) * ∑ i ∈ Finset.range 80,
              (bumpProfile (0 + i * (1 / 160 : ℚ)) * (0 + i * (1 / 160 : ℚ) : ℝ) ^ (2 * k)
                + 4 * (bumpProfile (0 + i * (1 / 160 : ℚ) + (1 / 160 : ℚ) / 2)
                  * (0 + i * (1 / 160 : ℚ) + (1 / 160 : ℚ) / 2 : ℝ) ^ (2 * k))
                + bumpProfile (0 + (i + 1) * (1 / 160 : ℚ))
                  * (0 + (i + 1) * (1 / 160 : ℚ) : ℝ) ^ (2 * k))
        = (∫ x in (0 : ℝ)..(1 / 2), bumpMomentDeriv k 0 x)
          - 1 / 960 * ∑ x ∈ Finset.range 80,
              (bumpMomentDeriv k 0 (0 + x * (1 / 160))
                + 4 * bumpMomentDeriv k 0 (0 + x * (1 / 160) + 1 / 320)
                + bumpMomentDeriv k 0 (0 + (x + 1) * (1 / 160))) := by
      congr 1
      · exact intervalIntegral.integral_congr fun u _ =>
          (rfl : bumpProfile u * u ^ (2 * k) = bumpMomentDeriv k 0 u)
      · have hfac : (1 / 160 / 6 : ℝ) = 1 / 960 := by norm_num
        rw [hfac]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bumpMomentDeriv, bumpDeriv]
        push_cast
        ring
    rw [heq]
    refine le_trans hsimpson ?_
    norm_num
  convert herr using 2 <;> norm_num [Finset.sum_congr]

/-- The other Simpson half of the moment enclosure. -/
theorem mem_moment_right {k : ℕ} (hk : k ≤ 9) :
    Mem (∫ u in (1 / 2 : ℝ)..(63 / 64), bumpProfile u * u ^ (2 * k))
      (widenI (momentSimpsonI (1 / 2) (31 / 10240) 160 k) (errRightRat k)) := by
  have hnodes : ∀ p ∈ simpsonNodes (1 / 2) (31 / 10240) 160,
      p.1 ∈ Icc (0 : ℚ) (63 / 64) := by
    intro p hp
    have h := simpsonNodes_mem (by norm_num : (0 : ℚ) ≤ 31 / 10240) hp
    constructor
    · linarith [h.1]
    · refine le_trans h.2 ?_
      norm_num
  have hmem := mem_momentSimpsonI (k := k) hnodes
  rw [simpson_list_sum (fun u => bumpProfile u * u ^ (2 * k))] at hmem
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero]
    at hmem
  have hsimpson := simpson_composite_error_le (f := bumpMomentDeriv k 0)
    (f₁ := bumpMomentDeriv k 1) (f₂ := bumpMomentDeriv k 2) (f₃ := bumpMomentDeriv k 3)
    (f₄ := bumpMomentDeriv k 4) (a := 1 / 2) (w := 31 / 10240) (M := momentBound k)
    (by norm_num) 160
    (moment_chain (a := 1 / 2) (b := 1 / 2 + 160 * (31 / 10240)) (by norm_num)
      (by norm_num) (by norm_num))
    (moment_chain (a := 1 / 2) (b := 1 / 2 + 160 * (31 / 10240)) (by norm_num)
      (by norm_num) (by norm_num))
    (moment_chain (a := 1 / 2) (b := 1 / 2 + 160 * (31 / 10240)) (by norm_num)
      (by norm_num) (by norm_num))
    (moment_chain (a := 1 / 2) (b := 1 / 2 + 160 * (31 / 10240)) (by norm_num)
      (by norm_num) (by norm_num))
    (fun x hx => abs_bumpMomentDeriv_four_le ⟨by linarith [hx.1], by
      have : x ≤ 1 / 2 + 160 * (31 / 10240 : ℝ) := hx.2
      norm_num at this
      exact this⟩)
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero]
    at hsimpson
  refine mem_widenI hmem ?_
  have herr : |(∫ u in (1 / 2 : ℝ)..(63 / 64), bumpProfile u * u ^ (2 * k))
        - (31 / 10240 / 6 : ℝ) * ∑ i ∈ Finset.range 160,
            (bumpProfile (1 / 2 + i * (31 / 10240 : ℚ))
                * (1 / 2 + i * (31 / 10240 : ℚ) : ℝ) ^ (2 * k)
              + 4 * (bumpProfile (1 / 2 + i * (31 / 10240 : ℚ) + (31 / 10240 : ℚ) / 2)
                * (1 / 2 + i * (31 / 10240 : ℚ) + (31 / 10240 : ℚ) / 2 : ℝ) ^ (2 * k))
              + bumpProfile (1 / 2 + (i + 1) * (31 / 10240 : ℚ))
                * (1 / 2 + (i + 1) * (31 / 10240 : ℚ) : ℝ) ^ (2 * k))|
      ≤ errRightRat k := by
    refine le_trans ?_ (errRight_bound hk)
    have heq : (∫ u in (1 / 2 : ℝ)..(63 / 64), bumpProfile u * u ^ (2 * k))
          - (31 / 10240 / 6 : ℝ) * ∑ i ∈ Finset.range 160,
              (bumpProfile (1 / 2 + i * (31 / 10240 : ℚ))
                  * (1 / 2 + i * (31 / 10240 : ℚ) : ℝ) ^ (2 * k)
                + 4 * (bumpProfile (1 / 2 + i * (31 / 10240 : ℚ) + (31 / 10240 : ℚ) / 2)
                  * (1 / 2 + i * (31 / 10240 : ℚ) + (31 / 10240 : ℚ) / 2 : ℝ) ^ (2 * k))
                + bumpProfile (1 / 2 + (i + 1) * (31 / 10240 : ℚ))
                  * (1 / 2 + (i + 1) * (31 / 10240 : ℚ) : ℝ) ^ (2 * k))
        = (∫ x in (1 / 2 : ℝ)..(63 / 64), bumpMomentDeriv k 0 x)
          - 31 / 61440 * ∑ x ∈ Finset.range 160,
              (bumpMomentDeriv k 0 (1 / 2 + x * (31 / 10240))
                + 4 * bumpMomentDeriv k 0 (1 / 2 + x * (31 / 10240) + 31 / 20480)
                + bumpMomentDeriv k 0 (1 / 2 + (x + 1) * (31 / 10240))) := by
      congr 1
      · exact intervalIntegral.integral_congr fun u _ =>
          (rfl : bumpProfile u * u ^ (2 * k) = bumpMomentDeriv k 0 u)
      · have hfac : (31 / 10240 / 6 : ℝ) = 31 / 61440 := by norm_num
        rw [hfac]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [bumpMomentDeriv, bumpDeriv]
        push_cast
        ring
    rw [heq]
    refine le_trans hsimpson ?_
    norm_num
  convert herr using 2 <;> norm_num [Finset.sum_congr]

theorem moment_eq (k : ℕ) :
    moment k = 2 * ((∫ u in (0 : ℝ)..(1 / 2), bumpProfile u * u ^ (2 * k))
      + (∫ u in (1 / 2 : ℝ)..(63 / 64), bumpProfile u * u ^ (2 * k))
      + ∫ u in (63 / 64 : ℝ)..1, bumpProfile u * u ^ (2 * k)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => bumpProfile u * u ^ (2 * k))
      volume a b :=
    fun a b => (continuous_bumpProfile.mul (continuous_pow _)).intervalIntegrable a b
  have heven : (∫ u in (-1 : ℝ)..0, bumpProfile u * u ^ (2 * k))
      = ∫ u in (0 : ℝ)..1, bumpProfile u * u ^ (2 * k) := by
    have h := integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun u => bumpProfile u * u ^ (2 * k))
    simp only [neg_zero] at h
    rw [← h]
    refine integral_congr fun u _ => ?_
    rw [bumpProfile_even]
    congr 1
    exact Even.neg_pow ⟨k, by ring⟩ u
  have hsplit1 : moment k = 2 * ∫ u in (0 : ℝ)..1, bumpProfile u * u ^ (2 * k) := by
    unfold moment
    rw [← integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1), heven]
    ring
  have hsplit2 : (∫ u in (0 : ℝ)..1, bumpProfile u * u ^ (2 * k))
      = (∫ u in (0 : ℝ)..(1 / 2), bumpProfile u * u ^ (2 * k))
        + (∫ u in (1 / 2 : ℝ)..(63 / 64), bumpProfile u * u ^ (2 * k))
        + ∫ u in (63 / 64 : ℝ)..1, bumpProfile u * u ^ (2 * k) := by
    rw [← integral_add_adjacent_intervals (hint 0 (63 / 64)) (hint (63 / 64) 1),
      ← integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) (63 / 64))]
  rw [hsplit1, hsplit2]

theorem mem_momentI {k : ℕ} (hk : k ≤ 9) : Mem (moment k) (momentI k) := by
  have htail : Mem (∫ u in (63 / 64 : ℝ)..1, bumpProfile u * u ^ (2 * k))
      ⟨-1 / (64 * 10 ^ 13), 1 / (64 * 10 ^ 13)⟩ := by
    have h := abs_tail_le k
    rw [abs_le] at h
    constructor
    · push_cast
      linarith [h.1]
    · push_cast
      linarith [h.2]
  rw [moment_eq]
  exact mem_scaleI 2 (mem_addI (mem_addI (mem_moment_half hk) (mem_moment_right hk)) htail)

set_option maxHeartbeats 0 in
theorem mem_momentLit {k : ℕ} (hk : k ≤ 9) : Mem (moment k) (momentLit k) := by
  have hI := mem_momentI hk
  have hsub : (momentLit k).lo ≤ (momentI k).lo ∧ (momentI k).hi ≤ (momentLit k).hi := by
    interval_cases k <;> decide +kernel
  constructor
  · exact le_trans (by exact_mod_cast hsub.1) hI.1
  · exact le_trans hI.2 (by exact_mod_cast hsub.2)

theorem moment_nonneg (k : ℕ) : 0 ≤ moment k := by
  unfold moment
  refine intervalIntegral.integral_nonneg (by norm_num) fun u _ => ?_
  exact mul_nonneg (bumpProfile_nonneg u) (Even.pow_nonneg ⟨k, by ring⟩ u)

end GppMoments

#print axioms GppMoments.mem_momentLit

