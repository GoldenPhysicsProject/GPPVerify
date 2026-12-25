/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Turbo, Google-80 lane C)
-/
import GppVerify.RiemannHypothesis.IntervalEnclosure
import GppVerify.Upstream.DigammaVerticalBounds4
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Google-80 lane C, cluster 1: the `M = 11` threshold interval and Kronecker averaging

Two proved pieces from the cluster-1 verification (items 7 and 6); the other
eight items are classified in the lane report and are not re-asserted here.

* **Item 7 (`M = 11` threshold sharpness).** `log 210 < thresholdConstant < log 2310`,
  where `210 = 2·3·5·7` and `2310 = 2·3·5·7·11` are the primorials at `7` and
  `11`, and `rhoBar 0 = Re ψ(1/4) - log π = -γ - π/2 - 3 log 2 - log π`.
  Numerically `thresholdConstant = 5.3721834192…`, `log 210 = 5.3471075307…`
  (margin `0.0250759…`, so even `log 210 + 1/40 < thresholdConstant` holds) and
  `log 2310 = 7.7450028035…`. So the primorial log-sum first exceeds
  `thresholdConstant` exactly at the prime `11`, and the left inequality is the
  tight one. Proof: the in-tree interval enclosures `GppRho.mem_rhoI`
  (fourth-order digamma enclosure at `t = 0`) and `GppIvl.mem_logI`,
  compared by kernel `decide` on rationals. This is interval arithmetic on
  `ψ(1/4)` only; it says nothing about any contraction operator `C_M`,
  whose norm identity with this threshold is not in the tree
  (`BlaschkeFinite` records `M = 11` sharpness as open mechanism layer).

* **Item 6 (Kronecker ergodic averaging, character form).** For a nonzero
  frequency `λ` (in the prime-torus reading `λ = Σ_p k_p log p`, `k ≠ 0`,
  nonzero by unique factorisation; for `log 2, log 3` see
  `GppPhaseTorus.torusOrbit_log_two_three_injective`), the time average of
  the character `e^{iλt}` satisfies `‖(1/T) ∫₀ᵀ e^{iλt} dt‖ ≤ 2/(T|λ|)`
  and tends to `0`. This is the elementary character case of
  Kronecker–Weyl. A Baker-type lower bound for `|Σ k_p log p|` in terms of
  the heights of `k` is **not** proved and is not in Mathlib; the bound
  above is conditional on the displayed `λ ≠ 0` with `|λ|` explicit.
-/

open MeasureTheory Filter Topology
open scoped Interval

namespace GppGoogle80LaneC

open GppIvl

/-! ## Item 7: `log 210 < thresholdConstant < log 2310`

The constant is stated in its digamma form so this module needs only the
interval-arithmetic and digamma-enclosure imports. In the tree,
`GppPacketPairing.rhoBar 0 = Re ψ(1/4) - log π` by definition of `rhoBar`
(`zq 0 = 1/4`) and `GppPacketPairing.rhoBar_zero` gives
`rhoBar 0 = -γ - π/2 - 3 log 2 - log π`; hence `thresholdConstant` below is
`thresholdConstant`. That identification is cited, not re-proved here, to keep the
import closure light; the interval arithmetic itself is proved here. -/

/-- `thresholdConstant` in digamma form: `-(Re ψ(1/4) - log π)`. -/
noncomputable def thresholdConstant : ℝ :=
  -((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi)

/-- Enclosure of `log π` (as in `GppRho.logPiI`). -/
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

/-- Fourth-order digamma approximant at `a = 1/4`, `b = 0`, `M = 4`
(as in `GppRho.rhoG4I 0`). -/
def rhoG4I0 : Ivl :=
  subI (addI (scaleI (1 / 2) (logI ((15 / 4) ^ 2)))
      (constI (((15 / 4) ^ 2) / (((15 / 4) ^ 2) ^ 2) / 24)))
    (constI (∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2)))

/-- Node enclosure of `Re ψ(1/4) - log π` (as in `GppRho.rhoI 0`). -/
def rhoI0 : Ivl :=
  widenI (subI rhoG4I0 logPiI) (1 / 1000)

theorem mem_rhoI0 : Mem ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) rhoI0 := by
  have hG4 : Mem (Real.log ((15 / 4 : ℝ) ^ 2) / 2
        + ((15 / 4 : ℝ) ^ 2) / (((15 / 4 : ℝ) ^ 2) ^ 2) / 24
        - ∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2))
      rhoG4I0 := by
    have h := mem_subI (mem_addI (mem_scaleI (1 / 2)
        (mem_logI (q := (15 / 4) ^ 2) (by norm_num) (by norm_num)))
      (mem_constI (((15 / 4) ^ 2) / (((15 / 4) ^ 2) ^ 2) / 24)))
      (mem_constI (∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2)))
    have heq : Real.log ((15 / 4 : ℝ) ^ 2) / 2
          + ((15 / 4 : ℝ) ^ 2) / (((15 / 4 : ℝ) ^ 2) ^ 2) / 24
          - ∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2)
        = ((1 / 2 : ℚ) : ℝ) * Real.log (((15 / 4) ^ 2 : ℚ) : ℝ)
          + ((((15 / 4) ^ 2) / (((15 / 4) ^ 2) ^ 2) / 24 : ℚ) : ℝ)
          - ((∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2) : ℚ) : ℝ) := by
      simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
        Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
      congr 1
      · congr 1
        · ring
        · norm_num
      · apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
    rw [heq]
    exact h
  have hdig := Complex.re_digamma_mem_Icc4 (a := 1 / 4) (by norm_num) (0 : ℝ) 4 (by norm_num)
  refine mem_widenI (mem_subI hG4 mem_logPiI) ?_
  have hdig' : |(Complex.digamma ⟨1 / 4, (0 : ℝ)⟩).re
        - (Real.log ((15 / 4 : ℝ) ^ 2) / 2
          + ((15 / 4 : ℝ) ^ 2) / (((15 / 4 : ℝ) ^ 2) ^ 2) / 24
          - ∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2))|
      ≤ 1 / (32 * (15 / 4 : ℝ) ^ 4) := by
    refine le_trans (le_of_eq ?_) hdig
    congr 2
    · congr 1
      apply Complex.ext <;> simp
    · norm_num
      ring_nf
      simp [Finset.sum_congr]
  have heq : ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi)
      - (Real.log ((15 / 4 : ℝ) ^ 2) / 2
        + ((15 / 4 : ℝ) ^ 2) / (((15 / 4 : ℝ) ^ 2) ^ 2) / 24
        - ∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2)
        - Real.log Real.pi)
      = (Complex.digamma ⟨1 / 4, (0 : ℝ)⟩).re
        - (Real.log ((15 / 4 : ℝ) ^ 2) / 2
          + ((15 / 4 : ℝ) ^ 2) / (((15 / 4 : ℝ) ^ 2) ^ 2) / 24
          - ∑ k ∈ Finset.range 4, (1 / 4 + k) / ((1 / 4 + k) ^ 2)) := by
    have h1 : ((1 / 4 : ℝ) : ℂ) = ⟨1 / 4, (0 : ℝ)⟩ := by
      apply Complex.ext <;> simp
    rw [h1]
    ring
  rw [heq]
  refine le_trans hdig' (by norm_num)

/-- The two rational interval comparisons, in one kernel computation:
`(logI 210).hi + 1/40 < -rhoI0.hi` and `-rhoI0.lo < (logI 2310).lo`. -/
theorem threshold_decide_left : (logI 210).hi + 1 / 40 < -rhoI0.hi := by
  decide +kernel

theorem threshold_decide_right : -rhoI0.lo < (logI 2310).lo := by
  decide +kernel

/-- **Left threshold inequality (the tight one):** `log 210 < thresholdConstant`.
Margin numerically `0.0250759…`. -/
theorem log_210_lt_neg_rhoBar_zero : Real.log 210 < thresholdConstant := by
  have hlog := mem_logI (q := 210) (by norm_num) (by norm_num)
  have hrho := mem_rhoI0
  have hdec : (logI 210).hi < -rhoI0.hi := by linarith [threshold_decide_left]
  have hcast : ((logI 210).hi : ℝ) < (-rhoI0.hi : ℚ) := by exact_mod_cast hdec
  simp only [Rat.cast_neg] at hcast
  have h210 : Real.log ((210 : ℚ) : ℝ) = Real.log 210 := by norm_num
  rw [h210] at hlog
  unfold thresholdConstant
  linarith [hlog.2, hrho.2, hcast]

/-- The margin exceeds `1/40`: `log 210 + 1/40 < thresholdConstant`
(numerically the margin is `0.0250759… > 0.025`). -/
theorem log_210_add_inv_forty_lt_neg_rhoBar_zero :
    Real.log 210 + 1 / 40 < thresholdConstant := by
  have hlog := mem_logI (q := 210) (by norm_num) (by norm_num)
  have hrho := mem_rhoI0
  have hdec : (logI 210).hi + 1 / 40 < -rhoI0.hi := threshold_decide_left
  have hcast : (((logI 210).hi + 1 / 40 : ℚ) : ℝ) < (-rhoI0.hi : ℚ) := by
    exact_mod_cast hdec
  push_cast at hcast
  have h210 : Real.log ((210 : ℚ) : ℝ) = Real.log 210 := by norm_num
  rw [h210] at hlog
  unfold thresholdConstant
  linarith [hlog.2, hrho.2, hcast]

/-- **Right threshold inequality:** `thresholdConstant < log 2310` (loose;
numerically `5.3721834… < 7.7450028…`). -/
theorem neg_rhoBar_zero_lt_log_2310 : thresholdConstant < Real.log 2310 := by
  have hlog := mem_logI (q := 2310) (by norm_num) (by norm_num)
  have hrho := mem_rhoI0
  have hdec : -rhoI0.lo < (logI 2310).lo := threshold_decide_right
  have hcast : ((-rhoI0.lo : ℚ) : ℝ) < ((logI 2310).lo : ℝ) := by
    exact_mod_cast hdec
  simp only [Rat.cast_neg] at hcast
  have h2310 : Real.log ((2310 : ℚ) : ℝ) = Real.log 2310 := by norm_num
  rw [h2310] at hlog
  unfold thresholdConstant
  linarith [hlog.1, hrho.1, hcast]

/-- **Item 7, assembled:** `log 210 < thresholdConstant < log 2310`. -/
theorem m11_threshold_interval :
    Real.log 210 < thresholdConstant ∧ thresholdConstant < Real.log 2310 :=
  ⟨log_210_lt_neg_rhoBar_zero, neg_rhoBar_zero_lt_log_2310⟩

/-- Primorial reading of the left endpoint: `log 210 = log 2 + log 3 + log 5 + log 7`. -/
theorem log_210_eq_sum_primes :
    Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  have h : (210 : ℝ) = 2 * 3 * 5 * 7 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]

/-- Primorial reading of the right endpoint:
`log 2310 = log 2 + log 3 + log 5 + log 7 + log 11`. -/
theorem log_2310_eq_sum_primes :
    Real.log 2310 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
  have h : (2310 : ℝ) = 2 * 3 * 5 * 7 * 11 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

/-- **Item 7 in prime-sum form:** the sum of `log p` over `p ≤ 7` is below
`thresholdConstant`, and adjoining `p = 11` first exceeds it. -/
theorem prime_log_sum_threshold :
    Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 < thresholdConstant ∧
      thresholdConstant < Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
  constructor <;> linarith [m11_threshold_interval.1, m11_threshold_interval.2,
    log_210_eq_sum_primes, log_2310_eq_sum_primes]

/-! ## Item 6: Kronecker character averaging -/

/-- The unnormalised character integral is bounded by `2 / |λ|` for `λ ≠ 0`:
`‖∫₀ᵀ e^{iλt} dt‖ ≤ 2/|λ|`, for every real `T`. -/
theorem norm_integral_exp_mul_I_le {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I)‖ ≤ 2 / |lam| := by
  have hc : (lam : ℂ) * Complex.I ≠ 0 := by
    simp [hlam]
  have hint : (∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I))
      = (Complex.exp (lam * T * Complex.I) - 1) / ((lam : ℂ) * Complex.I) := by
    have h := integral_exp_mul_complex (c := (lam : ℂ) * Complex.I) hc (a := (0 : ℝ)) (b := T)
    have hcong : (∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I))
        = ∫ t in (0 : ℝ)..T, Complex.exp (((lam : ℂ) * Complex.I) * t) := by
      apply intervalIntegral.integral_congr
      intro t _
      congr 1
      push_cast
      ring
    rw [hcong, h]
    congr 1
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  rw [hint, norm_div]
  have hnum : ‖Complex.exp (lam * T * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (lam * T * Complex.I) - 1‖
        ≤ ‖Complex.exp (lam * T * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [show lam * T * Complex.I = ((lam * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
          norm_num
  have hden : ‖(lam : ℂ) * Complex.I‖ = |lam| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg lam)

/-- **Kronecker character average bound:** for `λ ≠ 0` and `T > 0`,
`‖(1/T) ∫₀ᵀ e^{iλt} dt‖ ≤ 2 / (T * |λ|)`. -/
theorem norm_time_average_exp_mul_I_le {lam T : ℝ} (hlam : lam ≠ 0) (hT : 0 < T) :
    ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I)‖
      ≤ 2 / (T * |lam|) := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I)‖
      ≤ T⁻¹ * (2 / |lam|) :=
        mul_le_mul_of_nonneg_left (norm_integral_exp_mul_I_le hlam T) (by positivity)
    _ = 2 / (T * |lam|) := by field_simp

/-- **Kronecker character averaging:** for `λ ≠ 0` the time average of
`e^{iλt}` tends to `0` as `T → ∞`. In the prime-torus reading
`λ = Σ_p k_p log p` with `k ≠ 0`; nonvanishing of such a `λ` is unique
factorisation, and a quantitative Baker lower bound for `|λ|` is not
asserted here. -/
theorem tendsto_time_average_exp_mul_I {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..T, Complex.exp (lam * t * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun T hT => norm_time_average_exp_mul_I_le hlam hT) ?_
  have h : Tendsto (fun T : ℝ => (2 / |lam|) * T⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 / |lam|)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  field_simp

end GppGoogle80LaneC

#print axioms GppGoogle80LaneC.m11_threshold_interval
#print axioms GppGoogle80LaneC.prime_log_sum_threshold
#print axioms GppGoogle80LaneC.norm_time_average_exp_mul_I_le
#print axioms GppGoogle80LaneC.tendsto_time_average_exp_mul_I
