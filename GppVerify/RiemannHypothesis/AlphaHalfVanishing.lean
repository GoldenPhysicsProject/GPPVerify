/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfShift
import Mathlib.Data.PNat.Interval

/-!
# The `α = 1/2` threshold, layer 2: the subcritical case `α < 1/2` forces `W = 0`

For `W : ℓ²(ℕ₊) → L²(ℝ)` bounded with `W C_p = T_{p,α} W` at every prime `p`, put `h = W e_1`, so
`W e_n = n^{-α} τ_{log n} h` (`AlphaHalfShift.intertwiner_orbit`).

**Window argument.** The autocorrelation `ρ(t) = ⟪h, τ_t h⟫` is continuous with `ρ(0) = ‖h‖²`, so
`Re ρ ≥ ‖h‖²/2` on `|t| ≤ δ`. Take `K` with `1/K ≤ δ` and the window `S_j = {Kj < n ≤ (K+1)j}`
of `j` integers, on which all pairs satisfy `|log m - log n| ≤ log(1 + 1/K) ≤ δ`. For
`a = ∑_{n ∈ S_j} e_n` (`‖a‖² = j`),
`‖W a‖² ≥ (‖h‖²/2) (∑_{n ∈ S_j} n^{-α})² ≥ c · j^{2-2α}`,
so `‖W a‖²/‖a‖² ≳ j^{1-2α} → ∞` when `α < 1/2`, contradicting boundedness unless `h = 0`; then
`W e_n = 0` for all `n` and `W = 0`.

This is a different route from the Plancherel/Lebesgue-point argument of the discovery note
(`d370cc2`) with the same conclusion; it uses only positive-definiteness of the autocorrelation
and continuity of translation, and needs no Fourier transform.
-/

noncomputable section

namespace GppAlphaHalfVanishing

open MeasureTheory GppPhiG1Operator GppPhiG1Intertwine GppAlphaHalfShift

/-- The inner product of two shifts of `h` is the autocorrelation at the difference. -/
theorem inner_shift_shift (h : L2R) (a b : ℝ) :
    inner ℂ (shift a h) (shift b h) = inner ℂ h (shift (b - a) h) := by
  have : shift b h = shift a (shift (b - a) h) := by
    rw [shift_shift, show a + (b - a) = b by ring]
  rw [this]
  exact (shift a).inner_map_map h _

/-- **Window lower bound.** If `Re ⟪h, τ_t h⟫ ≥ ‖h‖²/2` for `|t| ≤ δ`, and all logarithms of
indices in `S` lie within `δ` of each other, then
`‖∑_{n∈S} n^{-α} τ_{log n} h‖² ≥ (‖h‖²/2) (∑_{n∈S} n^{-α})²`. -/
theorem norm_sq_sum_lower (h : L2R) (δ α : ℝ)
    (hδ : ∀ t : ℝ, |t| ≤ δ → ‖h‖ ^ 2 / 2 ≤ (inner ℂ h (shift t h)).re) (S : Finset ℕ+)
    (hS : ∀ m ∈ S, ∀ n ∈ S, |Real.log ((n : ℕ) : ℝ) - Real.log ((m : ℕ) : ℝ)| ≤ δ) :
    ‖h‖ ^ 2 / 2 * (∑ n ∈ S, ((n : ℕ) : ℝ) ^ (-α)) ^ 2 ≤
      ‖∑ n ∈ S, ((((n : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) h‖ ^ 2 := by
  set c : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ) ^ (-α) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => Real.rpow_nonneg (posR' n).le _
  set v : ℕ+ → L2R := fun n => (c n : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) h with hv
  have h1 : ‖∑ n ∈ S, v n‖ ^ 2 = (inner ℂ (∑ n ∈ S, v n) (∑ n ∈ S, v n)).re := by
    have h0 : inner ℂ (∑ n ∈ S, v n) (∑ n ∈ S, v n) = ((‖∑ n ∈ S, v n‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h0, Complex.ofReal_re]
  rw [show ‖∑ n ∈ S, (((c n : ℝ) : ℂ)) • shift (Real.log ((n : ℕ) : ℝ)) h‖ ^ 2 =
    ‖∑ n ∈ S, v n‖ ^ 2 from rfl, h1, sum_inner]
  simp_rw [inner_sum, Complex.re_sum]
  rw [sq (∑ n ∈ S, c n), Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hmn : inner ℂ (v m) (v n) = ((c m * c n : ℝ) : ℂ) *
      inner ℂ h (shift (Real.log ((n : ℕ) : ℝ) - Real.log ((m : ℕ) : ℝ)) h) := by
    simp only [hv, inner_smul_left, inner_smul_right, inner_shift_shift]
    simp [Complex.conj_ofReal]
    rw [← mul_assoc, mul_comm (c n : ℂ) (c m : ℂ)]
  rw [hmn, Complex.re_ofReal_mul]
  have := hδ _ (hS m hm n hn)
  have hcc : 0 ≤ c m * c n := mul_nonneg (hc0 m) (hc0 n)
  nlinarith [mul_le_mul_of_nonneg_left this hcc]

/-- Near `t = 0` the autocorrelation of a nonzero `h` has real part at least `‖h‖²/2`. -/
theorem exists_delta (h : L2R) (hh : h ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → ‖h‖ ^ 2 / 2 ≤ (inner ℂ h (shift t h)).re := by
  have hcont : Continuous fun t : ℝ => (inner ℂ h (shift t h)).re :=
    Complex.continuous_re.comp (continuous_const.inner (continuous_shift h))
  have h0 : (inner ℂ h (shift 0 h)).re = ‖h‖ ^ 2 := by
    rw [shift_zero]
    have : inner ℂ h h = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hpos : 0 < ‖h‖ ^ 2 := by positivity
  have hmem : {t : ℝ | ‖h‖ ^ 2 / 2 < (inner ℂ h (shift t h)).re} ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.eventually (lt_mem_nhds (by show ‖h‖ ^ 2 / 2 < (inner ℂ h (shift 0 h)).re; rw [h0]; linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  exact (hball this).le

/-- The integer window `(K j, (K+1) j]`. -/
def window (K j : ℕ+) : Finset ℕ+ := Finset.Ioc (K * j) ((K + 1) * j)

theorem card_window (K j : ℕ+) : (window K j).card = (j : ℕ) := by
  unfold window
  rw [PNat.card_Ioc, PNat.mul_coe, PNat.mul_coe, PNat.add_coe]
  simp only [PNat.one_coe]
  have : (j : ℕ) ≤ ((K : ℕ) + 1) * j := by nlinarith [j.pos]
  rw [Nat.add_mul, one_mul]
  omega

theorem log_window_le (K j : ℕ+) {δ : ℝ} (hδ : 1 / ((K : ℕ) : ℝ) ≤ δ) :
    ∀ m ∈ window K j, ∀ n ∈ window K j,
      |Real.log ((n : ℕ) : ℝ) - Real.log ((m : ℕ) : ℝ)| ≤ δ := by
  intro m hm n hn
  unfold window at hm hn
  rw [Finset.mem_Ioc] at hm hn
  have hK : (0 : ℝ) < ((K : ℕ) : ℝ) := posR' K
  have hj : (0 : ℝ) < ((j : ℕ) : ℝ) := posR' j
  have hlo : ∀ x : ℕ+, (K * j) < x → x ≤ (K + 1) * j →
      ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) < ((x : ℕ) : ℝ) ∧
        ((x : ℕ) : ℝ) ≤ (((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ) := by
    intro x h1 h2
    constructor
    · have : ((K * j : ℕ+) : ℕ) < (x : ℕ) := h1
      rw [PNat.mul_coe] at this
      exact_mod_cast this
    · have : (x : ℕ) ≤ (((K + 1) * j : ℕ+) : ℕ) := h2
      rw [PNat.mul_coe, PNat.add_coe] at this
      exact_mod_cast this
  obtain ⟨hm1, hm2⟩ := hlo m hm.1 hm.2
  obtain ⟨hn1, hn2⟩ := hlo n hn.1 hn.2
  have hKj : 0 < ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) := mul_pos hK hj
  have key : ∀ x y : ℕ+, ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) < ((x : ℕ) : ℝ) →
      ((y : ℕ) : ℝ) ≤ (((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ) →
      Real.log ((y : ℕ) : ℝ) - Real.log ((x : ℕ) : ℝ) ≤ δ := by
    intro x y hx hy
    have hx0 : 0 < ((x : ℕ) : ℝ) := posR' x
    have hy0 : 0 < ((y : ℕ) : ℝ) := posR' y
    have h1 : Real.log ((y : ℕ) : ℝ) ≤ Real.log ((((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ)) :=
      Real.log_le_log hy0 hy
    have h2 : Real.log (((K : ℕ) : ℝ) * ((j : ℕ) : ℝ)) ≤ Real.log ((x : ℕ) : ℝ) :=
      Real.log_le_log hKj hx.le
    have h3 : Real.log ((((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ)) -
        Real.log (((K : ℕ) : ℝ) * ((j : ℕ) : ℝ)) ≤ 1 / ((K : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hKj.ne']
      have : (((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ) / (((K : ℕ) : ℝ) * ((j : ℕ) : ℝ)) =
          1 + 1 / ((K : ℕ) : ℝ) := by field_simp
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((K : ℕ) : ℝ) by positivity)
      linarith
    linarith
  rw [abs_le]
  constructor
  · have := key n m hn1 hm2
    linarith
  · exact key m n hm1 hn2

theorem inner_e_e (m n : ℕ+) : inner ℂ (e m) (e n) = if m = n then (1 : ℂ) else 0 := by
  unfold e
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

theorem norm_sq_sum_e (S : Finset ℕ+) : ‖∑ n ∈ S, e n‖ ^ 2 = (S.card : ℝ) := by
  have h0 : inner ℂ (∑ n ∈ S, e n) (∑ n ∈ S, e n) = ((‖∑ n ∈ S, e n‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h1 : inner ℂ (∑ n ∈ S, e n) (∑ n ∈ S, e n) = (S.card : ℂ) := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_e_e]
    simp
  rw [h1] at h0
  exact_mod_cast h0.symm

/-- **A bounded intertwiner of weight `α < 1/2` has `W e_1 = 0`.** -/
theorem orbit_base_zero {α : ℝ} (hα : α < 1 / 2) {W : L2seq →L[ℂ] L2R}
    (hW : IsIntertwiner α W) : W (e 1) = 0 := by
  by_contra hne
  set h : L2R := W (e 1) with hh
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta h hne
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hδ0
  let K : ℕ+ := Nat.succPNat K0
  have hKδ : 1 / ((K : ℕ) : ℝ) ≤ δ := by
    have : ((K : ℕ) : ℝ) = (K0 : ℝ) + 1 := by simp [K]
    rw [this]; exact hK0.le
  have hK : (0 : ℝ) < ((K : ℕ) : ℝ) := posR' K
  set κ : ℝ := min (((K : ℕ) : ℝ) ^ (-α)) ((((K : ℕ) : ℝ) + 1) ^ (-α)) with hκ
  have hκ0 : 0 < κ := lt_min (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (by linarith) _)
  have hh2 : 0 < ‖h‖ ^ 2 := by positivity
  set B : ℝ := 2 * ‖W‖ ^ 2 / (‖h‖ ^ 2 * κ ^ 2) with hB
  have hexp : 0 < 1 - 2 * α := by linarith
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop) (B + 1)).exists
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · subst h0
      simp only [Function.comp, Nat.cast_zero, Real.zero_rpow hexp.ne'] at hJ
      have : 0 ≤ B := by positivity
      linarith
    · exact h0
  set j : ℕ+ := ⟨J, hJ0⟩ with hj
  have hjR : (0 : ℝ) < ((j : ℕ) : ℝ) := posR' j
  have hjJ : ((j : ℕ) : ℝ) = (J : ℝ) := rfl
  -- lower bound on the weights
  have hc : ∀ n ∈ window K j, κ * ((j : ℕ) : ℝ) ^ (-α) ≤ ((n : ℕ) : ℝ) ^ (-α) := by
    intro n hn
    unfold window at hn
    rw [Finset.mem_Ioc] at hn
    have h1 : ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by
      have : ((K * j : ℕ+) : ℕ) < (n : ℕ) := hn.1
      rw [PNat.mul_coe] at this
      exact_mod_cast this.le
    have h2 : ((n : ℕ) : ℝ) ≤ (((K : ℕ) : ℝ) + 1) * ((j : ℕ) : ℝ) := by
      have : (n : ℕ) ≤ (((K + 1) * j : ℕ+) : ℕ) := hn.2
      rw [PNat.mul_coe, PNat.add_coe] at this
      exact_mod_cast this
    rcases le_total 0 (-α) with hneg | hneg
    · have := Real.rpow_le_rpow (by positivity) h1 hneg
      rw [Real.mul_rpow hK.le hjR.le] at this
      calc κ * ((j : ℕ) : ℝ) ^ (-α) ≤ ((K : ℕ) : ℝ) ^ (-α) * ((j : ℕ) : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hjR.le _)
        _ ≤ _ := this
    · have := Real.rpow_le_rpow_of_nonpos (by positivity) h2 hneg
      rw [Real.mul_rpow (by linarith) hjR.le] at this
      calc κ * ((j : ℕ) : ℝ) ^ (-α) ≤ ((((K : ℕ) : ℝ) + 1)) ^ (-α) * ((j : ℕ) : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hjR.le _)
        _ ≤ _ := this
  have hsumc : (j : ℝ) * (κ * ((j : ℕ) : ℝ) ^ (-α)) ≤ ∑ n ∈ window K j, ((n : ℕ) : ℝ) ^ (-α) := by
    have := Finset.card_nsmul_le_sum (window K j) (fun n => ((n : ℕ) : ℝ) ^ (-α))
      (κ * ((j : ℕ) : ℝ) ^ (-α)) hc
    rwa [card_window, nsmul_eq_mul] at this
  have hpos : 0 ≤ (j : ℝ) * (κ * ((j : ℕ) : ℝ) ^ (-α)) := by positivity
  have hlow := norm_sq_sum_lower h δ α hδ (window K j) (log_window_le K j hKδ)
  have hWA : W (∑ n ∈ window K j, e n) =
      ∑ n ∈ window K j, ((((n : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) • shift (Real.log ((n : ℕ) : ℝ)) h := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => intertwiner_orbit hW n
  have hup : ‖W (∑ n ∈ window K j, e n)‖ ^ 2 ≤ ‖W‖ ^ 2 * ((j : ℕ) : ℝ) := by
    have h1 := W.le_opNorm (∑ n ∈ window K j, e n)
    have h2 := norm_sq_sum_e (window K j)
    rw [card_window] at h2
    calc ‖W (∑ n ∈ window K j, e n)‖ ^ 2 ≤ (‖W‖ * ‖∑ n ∈ window K j, e n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖W‖ ^ 2 * ((j : ℕ) : ℝ) := by rw [mul_pow, h2]
  rw [← hWA] at hlow
  have hmain : ‖h‖ ^ 2 / 2 * ((j : ℕ) : ℝ) ^ 2 * κ ^ 2 * (((j : ℕ) : ℝ) ^ (-α)) ^ 2 ≤
      ‖W‖ ^ 2 * ((j : ℕ) : ℝ) := by
    have hsq : ((j : ℝ) * (κ * ((j : ℕ) : ℝ) ^ (-α))) ^ 2 ≤
        (∑ n ∈ window K j, ((n : ℕ) : ℝ) ^ (-α)) ^ 2 := pow_le_pow_left₀ hpos hsumc 2
    have hjj : ((j : ℕ) : ℝ) = (j : ℝ) := rfl
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ‖h‖ ^ 2 / 2)]
  -- convert `j^2 (j^{-α})^2 = j * j^(1-2α)`
  have hconv : ((j : ℕ) : ℝ) ^ 2 * (((j : ℕ) : ℝ) ^ (-α)) ^ 2 =
      ((j : ℕ) : ℝ) * ((j : ℕ) : ℝ) ^ (1 - 2 * α) := by
    have e1 : (((j : ℕ) : ℝ) ^ (-α)) ^ 2 = ((j : ℕ) : ℝ) ^ (-2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hjR.le]
      congr 1
      push_cast
      ring
    rw [e1, show 1 - 2 * α = 1 + (-2 * α) by ring, Real.rpow_add hjR, Real.rpow_one]
    ring
  have hfin : ‖h‖ ^ 2 / 2 * κ ^ 2 * ((j : ℕ) : ℝ) ^ (1 - 2 * α) ≤ ‖W‖ ^ 2 := by
    have h3 : ‖h‖ ^ 2 / 2 * κ ^ 2 * (((j : ℕ) : ℝ) * ((j : ℕ) : ℝ) ^ (1 - 2 * α)) ≤
        ‖W‖ ^ 2 * ((j : ℕ) : ℝ) := by
      rw [← hconv]; nlinarith [hmain]
    have h4 : (‖h‖ ^ 2 / 2 * κ ^ 2 * ((j : ℕ) : ℝ) ^ (1 - 2 * α)) * ((j : ℕ) : ℝ) ≤
        ‖W‖ ^ 2 * ((j : ℕ) : ℝ) := by nlinarith [h3]
    exact le_of_mul_le_mul_right h4 hjR
  have hJ' : B + 1 ≤ ((j : ℕ) : ℝ) ^ (1 - 2 * α) := hJ
  have hBB : ‖h‖ ^ 2 / 2 * κ ^ 2 * (B + 1) ≤ ‖W‖ ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hJ' (by positivity)) hfin
  have hBdef : ‖h‖ ^ 2 / 2 * κ ^ 2 * B = ‖W‖ ^ 2 := by
    rw [hB]; field_simp
  have : 0 < ‖h‖ ^ 2 / 2 * κ ^ 2 := by positivity
  nlinarith

/-- **Subcritical vanishing.** For `α < 1/2`, every bounded operator `W : ℓ²(ℕ₊) → L²(ℝ)` with
`W C_p = T_{p,α} W` at every prime `p` is zero (the unitary case `α = 0` and all `α < 0`
included). -/
theorem intertwiner_eq_zero_of_lt_half {α : ℝ} (hα : α < 1 / 2) {W : L2seq →L[ℂ] L2R}
    (hW : IsIntertwiner α W) : W = 0 := by
  have h1 := orbit_base_zero hα hW
  have hn : ∀ n : ℕ+, W (e n) = 0 := fun n => by
    rw [intertwiner_orbit hW n, h1]; simp
  exact eq_zero_of_forall_e hn

end GppAlphaHalfVanishing
