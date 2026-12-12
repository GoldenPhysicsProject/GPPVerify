/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Touchstone)
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Interval enclosures by reflection

Rational interval arithmetic with outward rounding to a `10⁻¹²` grid, for the certified
numerics of the window-class crossing formalization (`WindowCrossing`,
`SimpsonQuadrature`). Computations are plain structural recursion on `ℚ`, so enclosure
claims about concrete inputs are discharged by kernel `decide`; the soundness lemmas here
relate the computed intervals to the real quantities they enclose.

* `Ivl`, `Mem`: intervals and membership of a real number.
* `addI`, `subI`, `mulI`, `divI`, `scaleI`, `sumI`, `widenI`: arithmetic.
* `expI`: enclosure of `Real.exp q` for rational `q ≤ 30` (Taylor series after halving).
* `logI`: enclosure of `Real.log q` for rational `q ∈ [2⁻²⁰, 2²⁰]` (range reduction by
  powers of two, then the `atanh` series).
-/

namespace GppIvl

/-- A rational interval. -/
structure Ivl where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

/-- `x ∈ I` as real membership: `I.lo ≤ x ≤ I.hi`. -/
@[reducible]
def Mem (x : ℝ) (I : Ivl) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

/-- Round down to the `10⁻¹²` grid. -/
def roundDown (q : ℚ) : ℚ := (Rat.floor (q * 10 ^ 12) : ℚ) / 10 ^ 12

/-- Round up to the `10⁻¹²` grid. -/
def roundUp (q : ℚ) : ℚ := (-Rat.floor (-(q * 10 ^ 12)) : ℚ) / 10 ^ 12

theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  unfold roundDown
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 12)]
  have h : Rat.floor (q * 10 ^ 12) = ⌊q * 10 ^ 12⌋ := by
    rw [Rat.floor_def', Rat.floor_def]
  rw [h]
  exact Int.floor_le _

theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 12)]
  have h : -Rat.floor (-(q * 10 ^ 12)) = ⌈q * 10 ^ 12⌉ := by
    rw [Rat.ceil_def', Rat.floor_def, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]
  rw [← Int.cast_neg, h]
  exact Int.le_ceil _

/-- The point interval around a rational, rounded outward. -/
def constI (q : ℚ) : Ivl := ⟨roundDown q, roundUp q⟩

theorem mem_constI (q : ℚ) : Mem q (constI q) :=
  ⟨by exact_mod_cast roundDown_le q, by exact_mod_cast le_roundUp q⟩

def addI (I J : Ivl) : Ivl := ⟨roundDown (I.lo + J.lo), roundUp (I.hi + J.hi)⟩

theorem mem_addI {x y : ℝ} {I J : Ivl} (hx : Mem x I) (hy : Mem y J) :
    Mem (x + y) (addI I J) := by
  constructor
  · have h1 : ((roundDown (I.lo + J.lo) : ℚ) : ℝ) ≤ (I.lo : ℝ) + J.lo := by
      have := roundDown_le (I.lo + J.lo)
      exact_mod_cast this
    exact le_trans h1 (add_le_add hx.1 hy.1)
  · have h1 : (I.hi : ℝ) + J.hi ≤ ((roundUp (I.hi + J.hi) : ℚ) : ℝ) := by
      have := le_roundUp (I.hi + J.hi)
      exact_mod_cast this
    exact le_trans (add_le_add hx.2 hy.2) h1

def negI (I : Ivl) : Ivl := ⟨-I.hi, -I.lo⟩

theorem mem_negI {x : ℝ} {I : Ivl} (hx : Mem x I) : Mem (-x) (negI I) := by
  constructor <;> simp only [negI, Rat.cast_neg] <;> linarith [hx.1, hx.2]

def subI (I J : Ivl) : Ivl := addI I (negI J)

theorem mem_subI {x y : ℝ} {I J : Ivl} (hx : Mem x I) (hy : Mem y J) :
    Mem (x - y) (subI I J) := by
  have h := mem_addI hx (mem_negI hy)
  rwa [sub_eq_add_neg]

/-- Interval multiplication: min/max of the four corner products, rounded outward. -/
def mulI (I J : Ivl) : Ivl :=
  ⟨roundDown (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))),
   roundUp (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))⟩

theorem mem_mulI {x y : ℝ} {I J : Ivl} (hx : Mem x I) (hy : Mem y J) :
    Mem (x * y) (mulI I J) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  -- Corner products in ℝ.
  set A : ℝ := I.lo * J.lo with hA
  set B : ℝ := I.lo * J.hi with hB
  set C : ℝ := I.hi * J.lo with hC
  set D : ℝ := I.hi * J.hi with hD
  have hmin : min (min A B) (min C D) ≤ x * y := by
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · rcases le_total (I.lo : ℝ) 0 with h | h
      · refine le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h (le_trans hy0 hy2), mul_nonneg hx0 hy0]
      · rcases le_total (J.lo : ℝ) 0 with h' | h'
        · refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_trans hx0 hx2) h', mul_nonneg hx0 hy0]
        · refine le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ?_
          exact mul_le_mul hx1 hy1 h' hx0
    · refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
      have h1 : x * y ≥ x * J.lo := by
        exact mul_le_mul_of_nonneg_left hy1 hx0
      have h2 : x * J.lo ≥ I.hi * J.lo := by
        exact mul_le_mul_of_nonpos_right hx2 (le_trans hy1 hy0)
      linarith
    · refine le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
      have h1 : x * y ≥ I.lo * y := by
        exact mul_le_mul_of_nonneg_right hx1 hy0
      have h2 : I.lo * y ≥ I.lo * J.hi := by
        exact mul_le_mul_of_nonpos_left hy2 (le_trans hx1 hx0)
      linarith
    · rcases le_total 0 (I.hi : ℝ) with h | h
      · refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
        nlinarith [mul_nonpos_of_nonneg_of_nonpos h (le_trans hy1 hy0),
          mul_nonneg_of_nonpos_of_nonpos hx0 hy0]
      · rcases le_total 0 (J.hi : ℝ) with h' | h'
        · refine le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_trans hx1 hx0) h',
            mul_nonneg_of_nonpos_of_nonpos hx0 hy0]
        · refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
          nlinarith [mul_nonneg_of_nonpos_of_nonpos hx0 (sub_nonpos.mpr hy2),
            mul_nonneg_of_nonpos_of_nonpos h' (sub_nonpos.mpr hx2)]
  have hmax : x * y ≤ max (max A B) (max C D) := by
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      exact mul_le_mul hx2 hy2 hy0 (le_trans hx0 hx2)
    · rcases le_total (I.lo : ℝ) 0 with h | h
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h (le_trans hy1 hy0),
          mul_nonpos_of_nonneg_of_nonpos hx0 hy0]
      · rcases le_total 0 (J.hi : ℝ) with h' | h'
        · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
          nlinarith [mul_nonneg (le_trans hx0 hx2) h',
            mul_nonpos_of_nonneg_of_nonpos hx0 hy0]
        · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
          have h1 : x * y ≤ I.lo * y := by
            have htmp := mul_le_mul_of_nonpos_left hx1 hy0
            linarith
          have h2 : I.lo * y ≤ I.lo * J.hi := mul_le_mul_of_nonneg_left hy2 h
          rw [hB]
          linarith
    · rcases le_total (J.lo : ℝ) 0 with h | h
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_trans hx1 hx0) h,
          mul_nonpos_of_nonpos_of_nonneg hx0 hy0]
      · rcases le_total 0 (I.hi : ℝ) with h' | h'
        · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
          nlinarith [mul_nonneg h' (le_trans hy0 hy2),
            mul_nonpos_of_nonpos_of_nonneg hx0 hy0]
        · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
          have h1 : x * y ≤ x * J.lo := mul_le_mul_of_nonpos_left hy1 hx0
          have h2 : x * J.lo ≤ I.hi * J.lo := mul_le_mul_of_nonneg_right hx2 h
          rw [hC]
          linarith
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_trans hx1 hx0) (sub_nonpos.mpr hy1),
        mul_nonneg_of_nonpos_of_nonpos hy0 (sub_nonpos.mpr hx1)]
  constructor
  · have h1 : ((roundDown (min (min (I.lo * J.lo) (I.lo * J.hi))
        (min (I.hi * J.lo) (I.hi * J.hi))) : ℚ) : ℝ)
        ≤ min (min A B) (min C D) := by
      have h2 := roundDown_le (min (min (I.lo * J.lo) (I.lo * J.hi))
        (min (I.hi * J.lo) (I.hi * J.hi)))
      have h3 : ((min (min (I.lo * J.lo) (I.lo * J.hi))
          (min (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) = min (min A B) (min C D) := by
        push_cast [hA, hB, hC, hD]
        rfl
      rw [← h3]
      exact_mod_cast h2
    exact le_trans h1 hmin
  · have h1 : max (max A B) (max C D)
        ≤ ((roundUp (max (max (I.lo * J.lo) (I.lo * J.hi))
          (max (I.hi * J.lo) (I.hi * J.hi))) : ℚ) : ℝ) := by
      have h2 := le_roundUp (max (max (I.lo * J.lo) (I.lo * J.hi))
        (max (I.hi * J.lo) (I.hi * J.hi)))
      have h3 : ((max (max (I.lo * J.lo) (I.lo * J.hi))
          (max (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) = max (max A B) (max C D) := by
        push_cast [hA, hB, hC, hD]
        rfl
      rw [← h3]
      exact_mod_cast h2
    exact le_trans hmax h1

/-- Scale an interval by a rational. -/
def scaleI (q : ℚ) (I : Ivl) : Ivl := mulI (constI q) I

theorem mem_scaleI {x : ℝ} {I : Ivl} (q : ℚ) (hx : Mem x I) :
    Mem (q * x) (scaleI q I) :=
  mem_mulI (mem_constI q) hx

/-- Interval division by a positive interval. -/
def divI (I J : Ivl) : Ivl :=
  mulI I ⟨roundDown (1 / J.hi), roundUp (1 / J.lo)⟩

theorem mem_divI {x y : ℝ} {I J : Ivl} (hx : Mem x I) (hy : Mem y J)
    (hJ : 0 < J.lo) : Mem (x / y) (divI I J) := by
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le (by exact_mod_cast hJ) hy.1
  have hJhi : (0 : ℝ) < J.hi := lt_of_lt_of_le hypos hy.2
  have hinv : Mem (1 / y) ⟨roundDown (1 / J.hi), roundUp (1 / J.lo)⟩ := by
    constructor
    · have h1 : ((roundDown (1 / J.hi) : ℚ) : ℝ) ≤ 1 / (J.hi : ℝ) := by
        have h2 := roundDown_le (1 / J.hi)
        have h3 : ((1 / J.hi : ℚ) : ℝ) = 1 / (J.hi : ℝ) := by push_cast; ring
        rw [← h3]
        exact_mod_cast h2
      refine le_trans h1 ?_
      exact one_div_le_one_div_of_le hypos hy.2
    · have h1 : 1 / (J.lo : ℝ) ≤ ((roundUp (1 / J.lo) : ℚ) : ℝ) := by
        have h2 := le_roundUp (1 / J.lo)
        have h3 : ((1 / J.lo : ℚ) : ℝ) = 1 / (J.lo : ℝ) := by push_cast; ring
        rw [← h3]
        exact_mod_cast h2
      refine le_trans ?_ h1
      exact one_div_le_one_div_of_le (by exact_mod_cast hJ) hy.1
  have h := mem_mulI hx hinv
  rw [div_eq_mul_one_div]
  exact h

/-- Widen an interval by a nonnegative rational error on both sides. -/
def widenI (I : Ivl) (e : ℚ) : Ivl := ⟨roundDown (I.lo - e), roundUp (I.hi + e)⟩

theorem mem_widenI {x y : ℝ} {I : Ivl} {e : ℚ} (hx : Mem x I) (he : |y - x| ≤ e) :
    Mem y (widenI I e) := by
  obtain ⟨h1, h2⟩ := abs_le.mp he
  constructor
  · have h3 : ((roundDown (I.lo - e) : ℚ) : ℝ) ≤ (I.lo : ℝ) - e := by
      have h4 := roundDown_le (I.lo - e)
      have h5 : ((I.lo - e : ℚ) : ℝ) = (I.lo : ℝ) - e := by push_cast; ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans h3 ?_
    linarith [hx.1]
  · have h3 : (I.hi : ℝ) + e ≤ ((roundUp (I.hi + e) : ℚ) : ℝ) := by
      have h4 := le_roundUp (I.hi + e)
      have h5 : ((I.hi + e : ℚ) : ℝ) = (I.hi : ℝ) + e := by push_cast; ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans ?_ h3
    linarith [hx.2]

/-- Sum of a list of intervals. -/
def sumI (Is : List Ivl) : Ivl := Is.foldl addI ⟨0, 0⟩

theorem mem_sumI {xs : List ℝ} {Is : List Ivl} (h : List.Forall₂ Mem xs Is) :
    Mem xs.sum (sumI Is) := by
  have key : ∀ (acc : Ivl) (a : ℝ), Mem a acc →
      Mem (a + xs.sum) (Is.foldl addI acc) := by
    induction h with
    | nil => intro acc a ha; simpa using ha
    | cons hx _ ih =>
      intro acc a ha
      simp only [List.foldl_cons, List.sum_cons]
      have h' := ih (addI acc _) (a + _) (mem_addI ha hx)
      rwa [add_assoc] at h'
  have h0 := key ⟨0, 0⟩ 0 ⟨by simp, by simp⟩
  simpa [sumI] using h0

/-! ### Exponential enclosures -/

/-- Partial Taylor sum of `exp` at a rational, exact rational arithmetic. -/
def expSeries : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, q => expSeries n q + q ^ n / n.factorial

theorem expSeries_cast (n : ℕ) (q : ℚ) :
    (expSeries n q : ℝ) = ∑ m ∈ Finset.range n, (q : ℝ) ^ m / m.factorial := by
  induction n with
  | zero => simp [expSeries]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [expSeries]
    push_cast
    ring

/-- Taylor enclosure of `exp q` for `|q| ≤ 1`: 14 terms plus the `Real.exp_bound` error. -/
def expTaylorI (q : ℚ) : Ivl :=
  let S := expSeries 14 q
  let err := |q| ^ 14 * (15 / 1220496076800)
  ⟨roundDown (S - err), roundUp (S + err)⟩

theorem mem_expTaylorI {q : ℚ} (hq : |q| ≤ 1) : Mem (Real.exp q) (expTaylorI q) := by
  have hbound := Real.exp_bound (x := (q : ℝ)) (by exact_mod_cast hq) (n := 14) (by norm_num)
  rw [← expSeries_cast 14 q] at hbound
  norm_num at hbound
  have herr : ((|q| ^ 14 * (15 / 1220496076800) : ℚ) : ℝ)
      = |(q : ℝ)| ^ 14 * (15 / 1220496076800) := by
    push_cast
    ring
  obtain ⟨h1, h2⟩ := abs_le.mp hbound
  constructor
  · have h3 : ((roundDown (expSeries 14 q
        - |q| ^ 14 * (15 / 1220496076800)) : ℚ) : ℝ)
        ≤ (expSeries 14 q : ℝ) - |(q : ℝ)| ^ 14 * (15 / 1220496076800) := by
      have h4 := roundDown_le (expSeries 14 q - |q| ^ 14 * (15 / 1220496076800))
      have h5 : ((expSeries 14 q - |q| ^ 14 * (15 / 1220496076800) : ℚ) : ℝ)
          = (expSeries 14 q : ℝ)
            - |(q : ℝ)| ^ 14 * (15 / 1220496076800) := by
        rw [← herr]
        push_cast
        ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans h3 ?_
    linarith
  · have h3 : (expSeries 14 q : ℝ) + |(q : ℝ)| ^ 14 * (15 / 1220496076800)
        ≤ ((roundUp (expSeries 14 q
          + |q| ^ 14 * (15 / 1220496076800)) : ℚ) : ℝ) := by
      have h4 := le_roundUp (expSeries 14 q + |q| ^ 14 * (15 / 1220496076800))
      have h5 : ((expSeries 14 q + |q| ^ 14 * (15 / 1220496076800) : ℚ) : ℝ)
          = (expSeries 14 q : ℝ)
            + |(q : ℝ)| ^ 14 * (15 / 1220496076800) := by
        rw [← herr]
        push_cast
        ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans ?_ h3
    linarith

/-- Halving recursion for `exp`: Taylor at `|q| ≤ 1`, else square the half-argument. -/
def expAux : ℕ → ℚ → Ivl
  | 0, q => expTaylorI q
  | fuel + 1, q => if |q| ≤ 1 then expTaylorI q else
      let I := expAux fuel (q / 2)
      mulI I I

theorem mem_expAux : ∀ (fuel : ℕ) (q : ℚ), |q| ≤ 2 ^ fuel →
    Mem (Real.exp q) (expAux fuel q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hq
    simp only [pow_zero] at hq
    exact mem_expTaylorI hq
  | succ fuel ih =>
    intro q hq
    by_cases h1 : |q| ≤ 1
    · simp only [expAux, if_pos h1]
      exact mem_expTaylorI h1
    · have hhalf : |q / 2| ≤ 2 ^ fuel := by
        rw [abs_div, abs_two]
        rw [pow_succ] at hq
        linarith
      have hmem := ih (q / 2) hhalf
      have hsq := mem_mulI hmem hmem
      have hexp : Real.exp (q : ℝ) = Real.exp ((q / 2 : ℚ) : ℝ) * Real.exp ((q / 2 : ℚ) : ℝ) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      simp only [expAux, if_neg h1]
      rwa [hexp]

/-- Enclosure of `exp q` for rational `q ≤ 30`. Below `-30` the value is under `10⁻¹²`. -/
def expI (q : ℚ) : Ivl :=
  if q ≤ -30 then ⟨0, 1 / 10 ^ 12⟩ else expAux 6 q

theorem mem_expI {q : ℚ} (hq : q ≤ 30) : Mem (Real.exp q) (expI q) := by
  by_cases h1 : q ≤ -30
  · simp only [expI, if_pos h1]
    constructor
    · simp [Real.exp_nonneg]
    · show Real.exp (q : ℝ) ≤ ((1 / 10 ^ 12 : ℚ) : ℝ)
      have h2 : Real.exp (q : ℝ) ≤ Real.exp (-30) := by
        apply Real.exp_le_exp.mpr
        exact_mod_cast h1
      refine le_trans h2 ?_
      have h3 : Real.exp (30 : ℝ) ≥ 10 ^ 12 := by
        have h4 : Real.exp (1 : ℝ) ≥ 27 / 10 := by
          have := Real.exp_one_gt_d9
          norm_num at this ⊢
          linarith
        have h5 : Real.exp (30 : ℝ) = Real.exp 1 ^ 30 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h5]
        calc (10 : ℝ) ^ 12 ≤ (27 / 10) ^ 30 := by norm_num
          _ ≤ Real.exp 1 ^ 30 := by
              exact pow_le_pow_left₀ (by norm_num) h4 30
      have h6 : Real.exp (-30 : ℝ) = (Real.exp 30)⁻¹ := Real.exp_neg 30
      rw [h6]
      calc (Real.exp 30)⁻¹ ≤ ((10 : ℝ) ^ 12)⁻¹ :=
            inv_anti₀ (by positivity) h3
        _ = ((1 / 10 ^ 12 : ℚ) : ℝ) := by push_cast; ring
  · simp only [expI, if_neg h1]
    refine mem_expAux 6 q ?_
    rw [abs_le]
    norm_num
    constructor <;> linarith

/-! ### Logarithm enclosures -/

/-- Enclosure of `log 2` from Mathlib's decimal bounds. -/
def log2I : Ivl := ⟨6931471803 / 10000000000, 6931471808 / 10000000000⟩

theorem mem_log2I : Mem (Real.log 2) log2I := by
  constructor
  · have h := Real.log_two_gt_d9
    norm_num [log2I] at h ⊢
    linarith
  · have h := Real.log_two_lt_d9
    norm_num [log2I] at h ⊢
    linarith

/-- Partial `atanh` series `Σ_{i<k} z^(2i+1)/(2i+1)`, exact rational arithmetic. -/
def atanhSeries : ℕ → ℚ → ℚ
  | 0, _ => 0
  | k + 1, z => atanhSeries k z + z ^ (2 * k + 1) / (2 * k + 1)

theorem atanhSeries_cast (k : ℕ) (z : ℚ) :
    (atanhSeries k z : ℝ) = ∑ i ∈ Finset.range k, (z : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  induction k with
  | zero => simp [atanhSeries]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [atanhSeries]
    push_cast
    ring

/-- Tail bound for the `atanh` series. -/
theorem atanh_tail_le {z : ℝ} (hz : |z| < 1) (k : ℕ) :
    |Real.log (1 + z) - Real.log (1 - z)
      - 2 * ∑ i ∈ Finset.range k, z ^ (2 * i + 1) / (2 * i + 1)|
      ≤ 2 * |z| ^ (2 * k + 1) / ((2 * k + 1) * (1 - z ^ 2)) := by
  set f : ℕ → ℝ := fun i => (2 : ℝ) * (1 / (2 * i + 1)) * z ^ (2 * i + 1) with hf
  have hsum : HasSum f (Real.log (1 + z) - Real.log (1 - z)) :=
    Real.hasSum_log_sub_log_of_abs_lt_one hz
  have hsumm : Summable f := hsum.summable
  have hsplit : (∑ i ∈ Finset.range k, f i) + ∑' i : ℕ, f (i + k)
      = Real.log (1 + z) - Real.log (1 - z) := by
    rw [hsumm.sum_add_tsum_nat_add k, hsum.tsum_eq]
  have hfin : (∑ i ∈ Finset.range k, f i)
      = 2 * ∑ i ∈ Finset.range k, z ^ (2 * i + 1) / (2 * i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    field_simp
  have hterm : ∀ i : ℕ, ‖f (i + k)‖
      ≤ (2 * |z| ^ (2 * k + 1) / (2 * k + 1)) * (|z| ^ 2) ^ i := by
    intro i
    have h1 : ‖f (i + k)‖ = 2 * |z| ^ (2 * (i + k) + 1) / (2 * (i + k) + 1) := by
      simp only [hf]
      rw [show (2 : ℝ) * (1 / (2 * ((i + k : ℕ) : ℝ) + 1)) * z ^ (2 * (i + k) + 1)
          = (2 / (2 * ((i + k : ℕ) : ℝ) + 1)) * z ^ (2 * (i + k) + 1) by ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      push_cast
      ring
    rw [h1]
    have hpow : |z| ^ (2 * (i + k) + 1) = |z| ^ (2 * k + 1) * (|z| ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hpow]
    have hden : (0 : ℝ) < 2 * k + 1 := by positivity
    have hden2 : (2 * (k : ℝ) + 1) ≤ 2 * (i + k) + 1 := by
      have hi : (0 : ℝ) ≤ i := by exact_mod_cast Nat.zero_le i
      linarith
    have hfrac : (2 * (|z| ^ (2 * k + 1) * (|z| ^ 2) ^ i)) / (2 * (i + k) + 1)
        ≤ (2 * (|z| ^ (2 * k + 1) * (|z| ^ 2) ^ i)) / (2 * k + 1) := by
      exact div_le_div_of_nonneg_left (by positivity) hden hden2
    refine le_trans hfrac (le_of_eq ?_)
    field_simp
  have hz2lt : |z| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg z) hz two_ne_zero
  have hgeo : Summable fun i : ℕ => (2 * |z| ^ (2 * k + 1) / (2 * k + 1)) * (|z| ^ 2) ^ i :=
    Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) hz2lt)
  have hnorm_summ : Summable fun i : ℕ => ‖f (i + k)‖ :=
    Summable.of_norm_bounded hgeo (fun i => by
      rw [Real.norm_eq_abs, abs_norm]
      exact hterm i)
  have htail : ‖∑' i : ℕ, f (i + k)‖
      ≤ 2 * |z| ^ (2 * k + 1) / ((2 * k + 1) * (1 - z ^ 2)) := by
    refine le_trans (norm_tsum_le_tsum_norm hnorm_summ) ?_
    refine le_trans (hasSum_le hterm hnorm_summ.hasSum hgeo.hasSum) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz2lt]
    have hz2 : (1 : ℝ) - |z| ^ 2 = 1 - z ^ 2 := by rw [sq_abs]
    rw [hz2]
    field_simp
    exact le_rfl
  have heq : Real.log (1 + z) - Real.log (1 - z)
        - 2 * ∑ i ∈ Finset.range k, z ^ (2 * i + 1) / (2 * i + 1)
      = ∑' i : ℕ, f (i + k) := by
    linarith [hsplit, hfin]
  rw [heq, ← Real.norm_eq_abs]
  exact htail

/-- `atanh`-series enclosure of `log r` for `r ∈ [1, 2)`. -/
def logNearI (r : ℚ) : Ivl :=
  let z := (r - 1) / (r + 1)
  let S := 2 * atanhSeries 12 z
  let err := 2 * |z| ^ 25 / (25 * (1 - z ^ 2))
  ⟨roundDown (S - err), roundUp (S + err)⟩

theorem mem_logNearI {r : ℚ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    Mem (Real.log r) (logNearI r) := by
  set z : ℚ := (r - 1) / (r + 1) with hz
  have hrpos : (0 : ℚ) < r := by linarith
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have hz1 : z < 1 / 3 := by
    rw [hz, div_lt_iff₀ (by linarith : (0 : ℚ) < r + 1)]
    linarith
  have hzabs : |(z : ℝ)| < 1 := by
    rw [abs_of_nonneg (by exact_mod_cast hz0)]
    have hcast : ((z : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hz1
    push_cast at hcast
    linarith
  have hlog : Real.log (r : ℝ) = Real.log (1 + z) - Real.log (1 - z) := by
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have e0 : (r : ℝ) = (1 + z) / (1 - z) := by
      rw [hz]
      push_cast
      field_simp
      ring
    rw [e0, Real.log_div]
    · have hz0' : (0 : ℝ) ≤ z := by exact_mod_cast hz0
      positivity
    · have hcast : ((z : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hz1
      push_cast at hcast
      exact ne_of_gt (by linarith)
  have htail := atanh_tail_le hzabs 12
  rw [← atanhSeries_cast 12 z] at htail
  norm_num at htail
  have herr : ((2 * |z| ^ 25 / (25 * (1 - z ^ 2)) : ℚ) : ℝ)
      = 2 * |(z : ℝ)| ^ 25 / (25 * (1 - (z : ℝ) ^ 2)) := by
    push_cast
    ring
  obtain ⟨h1, h2⟩ := abs_le.mp htail
  rw [hlog]
  constructor
  · have h3 : ((roundDown (2 * atanhSeries 12 z
        - 2 * |z| ^ 25 / (25 * (1 - z ^ 2))) : ℚ) : ℝ)
        ≤ 2 * (atanhSeries 12 z : ℝ)
          - 2 * |(z : ℝ)| ^ 25 / (25 * (1 - (z : ℝ) ^ 2)) := by
      have h4 := roundDown_le (2 * atanhSeries 12 z - 2 * |z| ^ 25 / (25 * (1 - z ^ 2)))
      have h5 : ((2 * atanhSeries 12 z - 2 * |z| ^ 25 / (25 * (1 - z ^ 2)) : ℚ) : ℝ)
          = 2 * (atanhSeries 12 z : ℝ)
            - 2 * |(z : ℝ)| ^ 25 / (25 * (1 - (z : ℝ) ^ 2)) := by
        rw [← herr]
        push_cast
        ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans h3 ?_
    linarith
  · have h3 : 2 * (atanhSeries 12 z : ℝ)
        + 2 * |(z : ℝ)| ^ 25 / (25 * (1 - (z : ℝ) ^ 2))
        ≤ ((roundUp (2 * atanhSeries 12 z
          + 2 * |z| ^ 25 / (25 * (1 - z ^ 2))) : ℚ) : ℝ) := by
      have h4 := le_roundUp (2 * atanhSeries 12 z + 2 * |z| ^ 25 / (25 * (1 - z ^ 2)))
      have h5 : ((2 * atanhSeries 12 z + 2 * |z| ^ 25 / (25 * (1 - z ^ 2)) : ℚ) : ℝ)
          = 2 * (atanhSeries 12 z : ℝ)
            + 2 * |(z : ℝ)| ^ 25 / (25 * (1 - (z : ℝ) ^ 2)) := by
        rw [← herr]
        push_cast
        ring
      rw [← h5]
      exact_mod_cast h4
    refine le_trans ?_ h3
    linarith

/-- Range-reduction recursion for `log`: halve/double toward `[1, 2)`, tracking `log 2`. -/
def logAux : ℕ → ℚ → Ivl
  | 0, r => logNearI r
  | fuel + 1, r => if 2 ≤ r then addI (logAux fuel (r / 2)) log2I
      else if r < 1 then subI (logAux fuel (2 * r)) log2I
      else logNearI r

theorem mem_logAux : ∀ (fuel : ℕ) (r : ℚ), (1 / 2) ^ fuel ≤ r → r < 2 ^ (fuel + 1) →
    Mem (Real.log r) (logAux fuel r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr1 hr2
    simp only [pow_zero] at hr1
    norm_num at hr2
    exact mem_logNearI hr1 hr2
  | succ fuel ih =>
    intro r hr1 hr2
    by_cases h2 : 2 ≤ r
    · have hmem := ih (r / 2) (by
        have hle1 : (1 / 2 : ℚ) ^ fuel ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (by
        rw [pow_succ] at hr2
        linarith)
      have hlog : Real.log (r : ℝ) = Real.log ((r / 2 : ℚ) : ℝ) + Real.log 2 := by
        have hrpos : (0 : ℝ) < r := by exact_mod_cast (by linarith : (0 : ℚ) < r)
        rw [show ((r / 2 : ℚ) : ℝ) = r / 2 by push_cast; ring,
          ← Real.log_mul (div_ne_zero (ne_of_gt hrpos) two_ne_zero) (by norm_num)]
        congr 1
        ring
      simp only [logAux, if_pos h2]
      rw [hlog]
      exact mem_addI hmem mem_log2I
    · by_cases h1 : r < 1
      · have hmem := ih (2 * r) (by
          rw [pow_succ] at hr1
          linarith) (by
          have hge : (2 : ℚ) ≤ 2 ^ (fuel + 1) := by
            calc (2 : ℚ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (fuel + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
          linarith)
        have hlog : Real.log (r : ℝ) = Real.log ((2 * r : ℚ) : ℝ) - Real.log 2 := by
          have hrpos : (0 : ℝ) < r := by
            have : (0 : ℚ) < r := lt_of_lt_of_le (by positivity) hr1
            exact_mod_cast this
          rw [show ((2 * r : ℚ) : ℝ) = 2 * r by push_cast; ring,
            Real.log_mul (by norm_num) (ne_of_gt hrpos)]
          ring
        simp only [logAux, if_neg h2, if_pos h1]
        rw [hlog]
        exact mem_subI hmem mem_log2I
      · simp only [logAux, if_neg h2, if_neg h1]
        exact mem_logNearI (le_of_not_gt h1) (lt_of_not_ge h2)

/-- Enclosure of `log q` for rational `q ∈ [2⁻²⁰, 2²¹)`. -/
def logI (q : ℚ) : Ivl := logAux 20 q

theorem mem_logI {q : ℚ} (hq1 : (1 / 2) ^ 20 ≤ q) (hq2 : q < 2 ^ 21) :
    Mem (Real.log q) (logI q) :=
  mem_logAux 20 q hq1 hq2

/-! ### Sanity receipts: the kernel computes these enclosures. -/

theorem expI_neg_one_hi : (expI (-1)).hi < 37 / 100 := by decide +kernel

theorem expI_neg_one_lo : 36 / 100 < (expI (-1)).lo := by decide +kernel

theorem logI_two_lo : 69 / 100 < (logI 2).lo := by decide +kernel

theorem logI_two_hi : (logI 2).hi < 70 / 100 := by decide +kernel

end GppIvl

#print axioms GppIvl.mem_expI
#print axioms GppIvl.mem_logI
#print axioms GppIvl.mem_mulI
