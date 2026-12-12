import GppVerify.RiemannHypothesis.LatticeEdgePrimePairing

/-!
# Finite-place phase transport

For a finite set `S` of integers `p ≥ 2`, the finite-place phase symbol is the product
over `p ∈ S` of the local ratios
`(1 - exp (-(1 + iτ) log p)) / (1 - exp (-(1 - iτ) log p))`, and its delay is the finite
sum over `p ∈ S` of the series
`-2 * ∑' k, log p * (p ^ (k + 1))⁻¹ * cos (τ * (k + 1) * log p)`.

The results proved here, under the hypothesis `∀ p ∈ S, 2 ≤ p`, are:

* `norm_uS`: the symbol has norm `1` at every real `τ`.
* `hasDerivAt_uS`: the derivative of the symbol at `τ` is
  `-(I * D_S S τ) * uS S τ`.
* `integral_hline_mul_delay`: for a test function `g`, pairing the delay against
  `hline g` gives `-2π` times the finite sum over `p ∈ S` of the series
  `∑' k, log p * (p ^ (k + 1))⁻¹ * (g ((k + 1) * log p) + g (-((k + 1) * log p)))`.
-/

open Complex MeasureTheory Filter Topology GppMeyerSpectralWeil GppArchimedeanId
  GppLatticeEdge

namespace GppFinitePlacePhase

/-- The local phase factor at a place `p`, evaluated at height `τ`:
`(1 - exp (-(1 + iτ) log p)) / (1 - exp (-(1 - iτ) log p))`. -/
noncomputable def placeFactor (p : ℕ) (τ : ℝ) : ℂ :=
  (1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) /
    (1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)))

/-- The finite-place phase symbol: the product of the local factors over `p ∈ S`. -/
noncomputable def uS (S : Finset ℕ) (τ : ℝ) : ℂ :=
  ∏ p ∈ S, placeFactor p τ

/-- The local delay at a place `p`:
`-2 * ∑' k, log p * (p ^ (k + 1))⁻¹ * cos (τ * (k + 1) * log p)`. -/
noncomputable def placeDelay (p : ℕ) (τ : ℝ) : ℝ :=
  -2 * ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
    Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))

/-- The finite-place delay: `-2` times the sum over `p ∈ S` of the local series
`∑' k, log p * (p ^ (k + 1))⁻¹ * cos (τ * (k + 1) * log p)`. -/
noncomputable def D_S (S : Finset ℕ) (τ : ℝ) : ℝ :=
  -2 * ∑ p ∈ S, ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
    Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))

lemma log_nonneg_of_two_le {p : ℕ} (hp : 2 ≤ p) : 0 ≤ Real.log (p : ℝ) := by
  apply Real.log_nonneg
  exact_mod_cast (by omega : 1 ≤ p)

lemma norm_exp_place_add {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    ‖Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))‖ =
      (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set L := Real.log (p : ℝ) with hL
  rw [Complex.norm_exp]
  have hre : (-(1 + Complex.I * (τ : ℂ)) * (L : ℂ)).re = -L := by simp
  rw [hre, Real.exp_neg, hL, Real.exp_log hp0]

lemma norm_exp_place_sub {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    ‖Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))‖ =
      (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set L := Real.log (p : ℝ) with hL
  rw [Complex.norm_exp]
  have hre : (-(1 - Complex.I * (τ : ℂ)) * (L : ℂ)).re = -L := by simp
  rw [hre, Real.exp_neg, hL, Real.exp_log hp0]

lemma inv_lt_one_of_two_le {p : ℕ} (hp : 2 ≤ p) : (p : ℝ)⁻¹ < 1 := by
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast (by omega : 1 < p)

lemma one_sub_exp_add_ne_zero {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) = 1 :=
    (sub_eq_zero.mp h).symm
  have hnorm := norm_exp_place_add hp τ
  rw [h1] at hnorm
  simp at hnorm
  linarith [inv_lt_one_of_two_le hp]

lemma one_sub_exp_sub_ne_zero {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) = 1 :=
    (sub_eq_zero.mp h).symm
  have hnorm := norm_exp_place_sub hp τ
  rw [h1] at hnorm
  simp at hnorm
  linarith [inv_lt_one_of_two_le hp]

lemma conj_one_sub_exp_add (p : ℕ) (τ : ℝ) :
    (starRingEnd ℂ)
        (1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) =
      1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
  set L := Real.log (p : ℝ) with hL
  rw [map_sub, map_one, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma norm_placeFactor {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) : ‖placeFactor p τ‖ = 1 := by
  unfold placeFactor
  rw [norm_div, ← conj_one_sub_exp_add p τ, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (one_sub_exp_add_ne_zero hp τ))]

/-- The finite-place phase symbol has norm `1` at every real height, under the
hypothesis that every `p ∈ S` satisfies `2 ≤ p`. -/
theorem norm_uS {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (τ : ℝ) : ‖uS S τ‖ = 1 := by
  unfold uS
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p hp => norm_placeFactor (hS p hp) τ)

lemma delay_eq_sum_placeDelay (S : Finset ℕ) (τ : ℝ) :
    D_S S τ = ∑ p ∈ S, placeDelay p τ := by
  unfold D_S placeDelay
  rw [Finset.mul_sum]

/-- Summability of the local coefficient series against a bounded sequence `c`,
for `2 ≤ p`. -/
lemma summable_log_inv_mul {p : ℕ} (hp : 2 ≤ p) {c : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ M) :
    Summable fun k : ℕ => Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ * c k := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log (p : ℝ) := log_nonneg_of_two_le hp
  have hbound_summable :
      Summable fun k : ℕ => (Real.log (p : ℝ) * M) * (1 / 2 : ℝ) ^ (k + 1) := by
    have hgeo : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h := hgeo.mul_left ((Real.log (p : ℝ) * M) * (1 / 2 : ℝ))
    refine h.congr fun k => ?_
    rw [pow_succ]
    ring
  refine Summable.of_norm_bounded hbound_summable fun k => ?_
  have hinv : ((p : ℝ) ^ (k + 1))⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have h1 : ((p : ℝ) ^ (k + 1))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ (by norm_num) hpR _
    refine h1.trans_eq ?_
    rw [← inv_pow]
    norm_num
  have hinv_nonneg : 0 ≤ ((p : ℝ) ^ (k + 1))⁻¹ := by positivity
  calc ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ * c k‖
      = Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ * ‖c k‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hlog,
          Real.norm_of_nonneg hinv_nonneg]
    _ ≤ Real.log (p : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * M := by
        apply mul_le_mul _ (hc k) (norm_nonneg _) _
        · exact mul_le_mul_of_nonneg_left hinv hlog
        · exact mul_nonneg hlog (by positivity)
    _ = (Real.log (p : ℝ) * M) * (1 / 2 : ℝ) ^ (k + 1) := by ring

lemma summable_placeTerm {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Summable fun k : ℕ => Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
      Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  refine summable_log_inv_mul hp (M := 1) (by norm_num) fun k => ?_
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

lemma ofReal_cos_eq (x : ℝ) :
    ((Real.cos x : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ)))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
  have e2 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
  rw [e1, e2]

lemma exp_place_add_eq {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) =
      ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) *
        ((Real.log (p : ℝ) : ℝ) : ℂ))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set L := Real.log (p : ℝ) with hL
  have harg : -(1 + Complex.I * (τ : ℂ)) * (L : ℂ) =
      ((-L : ℝ) : ℂ) + (-(Complex.I * (τ : ℂ) * (L : ℂ))) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, hL, Real.exp_log hp0,
    Complex.ofReal_inv, Complex.ofReal_natCast]

lemma exp_place_sub_eq {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) =
      ((p : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (τ : ℂ) *
        ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set L := Real.log (p : ℝ) with hL
  have harg : -(1 - Complex.I * (τ : ℂ)) * (L : ℂ) =
      ((-L : ℝ) : ℂ) + (Complex.I * (τ : ℂ) * (L : ℂ)) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, hL, Real.exp_log hp0,
    Complex.ofReal_inv, Complex.ofReal_natCast]

lemma exp_place_add_pow {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) (k : ℕ) :
    (Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1) =
      (((p : ℝ) ^ (k + 1))⁻¹ : ℂ) *
        Complex.exp (-(Complex.I *
          ((τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))) := by
  rw [exp_place_add_eq hp τ, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  · rw [← Complex.ofReal_pow, inv_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  · congr 1
    push_cast
    ring

lemma exp_place_sub_pow {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) (k : ℕ) :
    (Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1) =
      (((p : ℝ) ^ (k + 1))⁻¹ : ℂ) *
        Complex.exp (Complex.I *
          ((τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
  rw [exp_place_sub_eq hp τ, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  · rw [← Complex.ofReal_pow, inv_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  · congr 1
    push_cast
    ring

lemma pow_add_pow_sub {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) (k : ℕ) :
    (Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1) +
        (Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1) =
      ((2 * ((p : ℝ) ^ (k + 1))⁻¹ *
        Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) := by
  rw [exp_place_add_pow hp τ k, exp_place_sub_pow hp τ k]
  have hcos := ofReal_cos_eq (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))
  have hR : ((2 * ((p : ℝ) ^ (k + 1))⁻¹ *
        Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
      2 * (((p : ℝ) ^ (k + 1))⁻¹ : ℂ) *
        ((Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hR, hcos]
  ring

lemma div_one_sub_eq_tsum_pow {z : ℂ} (hz : ‖z‖ < 1) :
    z / (1 - z) = ∑' k : ℕ, z ^ (k + 1) := by
  calc z / (1 - z) = z * (1 - z)⁻¹ := div_eq_mul_inv z _
    _ = z * ∑' k : ℕ, z ^ k := by rw [tsum_geometric_of_norm_lt_one hz]
    _ = ∑' k : ℕ, z ^ (k + 1) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k => (pow_succ' z k).symm

lemma summable_pow_succ {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ => z ^ (k + 1) := by
  refine ((summable_geometric_of_norm_lt_one hz).mul_left z).congr fun k => ?_
  exact (pow_succ' z k).symm

lemma placeDelay_eq (p : ℕ) (τ : ℝ) :
    placeDelay p τ =
      -2 * (Real.log (p : ℝ) * ∑' k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ *
        Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
  unfold placeDelay
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- The logarithmic-derivative series identity at one place: for `2 ≤ p`,
`I * log p * (z / (1 - z) + w / (1 - w)) = -(I * placeDelay p τ)`, where
`z = exp (-(1 + iτ) log p)` and `w = exp (-(1 - iτ) log p)`. -/
lemma I_mul_log_mul_ratio_add {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) *
        (Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
            (1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ))) +
          Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
            (1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ)))) =
      -(Complex.I * (placeDelay p τ : ℂ)) := by
  have hz : ‖Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
      ((Real.log (p : ℝ) : ℝ) : ℂ))‖ < 1 := by
    rw [norm_exp_place_add hp τ]
    exact inv_lt_one_of_two_le hp
  have hw : ‖Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
      ((Real.log (p : ℝ) : ℝ) : ℂ))‖ < 1 := by
    rw [norm_exp_place_sub hp τ]
    exact inv_lt_one_of_two_le hp
  have hsum :
      Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
            (1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ))) +
          Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
            (1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ))) =
        ∑' k : ℕ,
          ((Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1) +
            (Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
              ((Real.log (p : ℝ) : ℝ) : ℂ))) ^ (k + 1)) := by
    rw [div_one_sub_eq_tsum_pow hz, div_one_sub_eq_tsum_pow hw,
      ← (summable_pow_succ hz).tsum_add (summable_pow_succ hw)]
  have hcast :
      (∑' k : ℕ, ((2 * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) =
        ((2 * ∑' k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum]
    congr 1
    calc (∑' k : ℕ, 2 * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))
        = ∑' k : ℕ, 2 * (((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) :=
          tsum_congr fun k => by ring
      _ = 2 * ∑' k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          tsum_mul_left
  calc Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
              (1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
                ((Real.log (p : ℝ) : ℝ) : ℂ))) +
            Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
              (1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
                ((Real.log (p : ℝ) : ℝ) : ℂ))))
        = Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) *
            ((2 * ∑' k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ *
              Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) := by
          rw [hsum, tsum_congr (pow_add_pow_sub hp τ), hcast]
    _ = -(Complex.I * (placeDelay p τ : ℂ)) := by
          rw [placeDelay_eq]
          push_cast
          ring

lemma hasDerivAt_one_sub_exp_add (p : ℕ) (τ : ℝ) :
    HasDerivAt
      (fun τ : ℝ => 1 - Complex.exp (-(1 + Complex.I * (τ : ℂ)) *
        ((Real.log (p : ℝ) : ℝ) : ℂ)))
      (Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(1 + Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ))) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have h2 := ((h1.const_mul Complex.I).const_add 1).neg.mul_const
    ((Real.log (p : ℝ) : ℝ) : ℂ)
  have hexp := (Complex.hasDerivAt_exp _).comp τ h2
  have hnum := hexp.const_sub 1
  convert hnum using 1
  · ext s
    simp
  · simp
    ring

lemma hasDerivAt_one_sub_exp_sub (p : ℕ) (τ : ℝ) :
    HasDerivAt
      (fun τ : ℝ => 1 - Complex.exp (-(1 - Complex.I * (τ : ℂ)) *
        ((Real.log (p : ℝ) : ℝ) : ℂ)))
      (-(Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(1 - Complex.I * (τ : ℂ)) * ((Real.log (p : ℝ) : ℝ) : ℂ)))) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have h2 := ((h1.const_mul Complex.I).const_sub 1).neg.mul_const
    ((Real.log (p : ℝ) : ℝ) : ℂ)
  have hexp := (Complex.hasDerivAt_exp _).comp τ h2
  have hden := hexp.const_sub 1
  convert hden using 1
  · ext s
    simp
  · simp
    ring

lemma quotient_deriv_eq {z w L d : ℂ} (hz : 1 - z ≠ 0) (hw : 1 - w ≠ 0)
    (h : Complex.I * L * (z / (1 - z) + w / (1 - w)) = -(Complex.I * d)) :
    ((Complex.I * L * z) * (1 - w) - (1 - z) * (-(Complex.I * L * w))) / (1 - w) ^ 2 =
      -(Complex.I * d) * ((1 - z) / (1 - w)) := by
  rw [← h]
  field_simp
  ring

/-- The derivative of one local factor at height `τ`, for `2 ≤ p`, is
`-(I * placeDelay p τ) * placeFactor p τ`. -/
lemma hasDerivAt_placeFactor {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    HasDerivAt (placeFactor p)
      (-(Complex.I * (placeDelay p τ : ℂ)) * placeFactor p τ) τ := by
  have hquot := (hasDerivAt_one_sub_exp_add p τ).div
    (hasDerivAt_one_sub_exp_sub p τ) (one_sub_exp_sub_ne_zero hp τ)
  refine hquot.congr_deriv ?_
  exact quotient_deriv_eq (one_sub_exp_add_ne_zero hp τ)
    (one_sub_exp_sub_ne_zero hp τ) (I_mul_log_mul_ratio_add hp τ)

/-- The derivative of the finite-place phase symbol at height `τ` is
`-(I * D_S S τ) * uS S τ`, under the hypothesis that every `p ∈ S` satisfies
`2 ≤ p`. -/
theorem hasDerivAt_uS {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (τ : ℝ) :
    HasDerivAt (uS S) (-(Complex.I * (D_S S τ : ℂ)) * uS S τ) τ := by
  have hprod := HasDerivAt.finsetProd (u := S)
    (f := fun p τ => placeFactor p τ)
    (f' := fun p => -(Complex.I * (placeDelay p τ : ℂ)) * placeFactor p τ)
    (fun p hp => hasDerivAt_placeFactor (hS p hp) τ)
  have hfun : (∏ p ∈ S, fun τ => placeFactor p τ) = uS S := by
    ext s
    simp [uS, Finset.prod_apply]
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hterm : ∀ p ∈ S,
      (∏ j ∈ S.erase p, placeFactor j τ) •
          (-(Complex.I * (placeDelay p τ : ℂ)) * placeFactor p τ) =
        (-(Complex.I * (placeDelay p τ : ℂ))) * ∏ j ∈ S, placeFactor j τ := by
    intro p hp
    rw [smul_eq_mul, ← Finset.prod_erase_mul S (fun j => placeFactor j τ) hp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : (∑ p ∈ S, -(Complex.I * (placeDelay p τ : ℂ))) =
      -(Complex.I * (D_S S τ : ℂ)) := by
    rw [delay_eq_sum_placeDelay]
    push_cast
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hsum]
  rfl

lemma norm_placeTerm_le {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) (k : ℕ) :
    ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
        Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ ≤
      Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := by
  have hlog : 0 ≤ Real.log (p : ℝ) := log_nonneg_of_two_le hp
  have hinv : 0 ≤ ((p : ℝ) ^ (k + 1))⁻¹ := by positivity
  calc ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖
      = Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          ‖Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hlog, Real.norm_of_nonneg hinv]
    _ ≤ Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlog hinv)
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    _ = Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := mul_one _

lemma summable_log_inv {p : ℕ} (hp : 2 ≤ p) :
    Summable fun k : ℕ => Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := by
  have h := summable_log_inv_mul hp (c := fun _ : ℕ => (1 : ℝ)) (M := 1)
    (by norm_num) (fun k => by simp)
  refine h.congr fun k => ?_
  ring

lemma summable_norm_placeTerm {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Summable fun k : ℕ => ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
      Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ := by
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => norm_placeTerm_le hp τ k) (summable_log_inv hp)

lemma norm_placeDelay_le {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    ‖placeDelay p τ‖ ≤
      2 * ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := by
  unfold placeDelay
  calc ‖-2 * ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖
      = 2 * ‖∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ := by
        rw [norm_mul]
        norm_num
    _ ≤ 2 * ∑' k : ℕ, ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_placeTerm hp τ)) (by norm_num)
    _ ≤ 2 * ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun k => norm_placeTerm_le hp τ k)
            (summable_norm_placeTerm hp τ) (summable_log_inv hp)) (by norm_num)

lemma continuous_placeDelay {p : ℕ} (hp : 2 ≤ p) : Continuous (placeDelay p) := by
  unfold placeDelay
  refine continuous_const.mul ?_
  refine continuous_tsum
    (u := fun k : ℕ => Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)
    (fun k => by fun_prop) (summable_log_inv hp) (fun k τ => ?_)
  exact norm_placeTerm_le hp τ k

lemma integrable_hline_mul_placeDelay {p : ℕ} (hp : 2 ≤ p) {g : ℝ → ℝ}
    (hg : IsTestFunction g) :
    Integrable fun τ : ℝ => hline g τ * (placeDelay p τ : ℂ) := by
  refine (hline_integrable hg).mul_bdd
    (c := 2 * ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)
    (Complex.continuous_ofReal.comp (continuous_placeDelay hp)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Complex.norm_real]
  exact norm_placeDelay_le hp τ

lemma integrable_hline_mul_exp_phase {g : ℝ → ℝ} (hg : IsTestFunction g) (v : ℝ) :
    Integrable fun τ : ℝ => hline g τ * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ))) := by
  refine (integrable_exp_mul_hline hg v).congr (ae_of_all _ fun τ => ?_)
  exact mul_comm _ _

/-- The pairing of one local series term against `hline g`: for `2 ≤ p` and a test
function `g`, the integral is `-2π` times
`log p * (p ^ (k + 1))⁻¹ * (g ((k + 1) * log p) + g (-((k + 1) * log p)))`. -/
lemma integral_hline_mul_placeTerm {p : ℕ} (_hp : 2 ≤ p) {g : ℝ → ℝ}
    (hg : IsTestFunction g) (k : ℕ) :
    ∫ τ : ℝ, hline g τ * ((-2 : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) =
      -((2 * Real.pi : ℝ) : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) with ha
  have hpoint : ∀ τ : ℝ,
      hline g τ * ((-2 : ℂ) *
          ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) =
        -((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : ℂ) *
          (hline g τ * Complex.exp (-(Complex.I * (τ : ℂ) * ((-a : ℝ) : ℂ))) +
            hline g τ * Complex.exp (-(Complex.I * (τ : ℂ) * (a : ℂ)))) := by
    intro τ
    have hcosarg : τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) = τ * a := by
      rw [ha]
      ring
    have e1 : Complex.exp (Complex.I * ((τ * a : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (τ : ℂ) * ((-a : ℝ) : ℂ))) := by
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (-(Complex.I * ((τ * a : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (τ : ℂ) * (a : ℂ))) := by
      congr 1
      push_cast
      ring
    have hcoeff : ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ : ℝ) : ℂ) *
          ((Real.cos (τ * a) : ℝ) : ℂ) := by
      rw [hcosarg]
      push_cast
      ring
    rw [hcoeff, ofReal_cos_eq, e1, e2]
    ring
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul,
    integral_add (integrable_hline_mul_exp_phase hg (-a))
      (integrable_hline_mul_exp_phase hg a),
    integral_hline_phase hg (-a), integral_hline_phase hg a]
  push_cast
  ring

/-- The pairing of one local delay against `hline g`: for `2 ≤ p` and a test
function `g`, the integral is `-2π` times the series
`∑' k, log p * (p ^ (k + 1))⁻¹ * (g ((k + 1) * log p) + g (-((k + 1) * log p)))`. -/
lemma integral_hline_mul_placeDelay {p : ℕ} (hp : 2 ≤ p) {g : ℝ → ℝ}
    (hg : IsTestFunction g) :
    ∫ τ : ℝ, hline g τ * (placeDelay p τ : ℂ) =
      -((2 * Real.pi : ℝ) : ℂ) *
        ((∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) := by
  have hpoint : ∀ τ : ℝ, hline g τ * (placeDelay p τ : ℂ) =
      ∑' k : ℕ, hline g τ * ((-2 : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) := by
    intro τ
    unfold placeDelay
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    ring
  have hInt : ∀ k : ℕ, Integrable fun τ : ℝ => hline g τ * ((-2 : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) := by
    intro k
    refine (hline_integrable hg).mul_bdd
      (c := 2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹))
      (by fun_prop : Continuous fun τ : ℝ => (-2 : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    calc ‖(-2 : ℂ) *
            ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
              Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)‖
        = 2 * ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ := by
          rw [norm_mul, Complex.norm_real]
          norm_num
      _ ≤ 2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (norm_placeTerm_le hp τ k) (by norm_num)
  have hnorm_bound : ∀ k : ℕ,
      (∫ τ : ℝ, ‖hline g τ * ((-2 : ℂ) *
          ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))‖) ≤
        (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) *
          ∫ τ : ℝ, ‖hline g τ‖ := by
    intro k
    have hpoint_norm : ∀ τ : ℝ,
        ‖hline g τ * ((-2 : ℂ) *
            ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
              Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))‖ ≤
          (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) * ‖hline g τ‖ := by
      intro τ
      rw [norm_mul]
      have hbound : ‖(-2 : ℂ) *
            ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
              Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)‖ ≤
          2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) := by
        calc ‖(-2 : ℂ) *
                ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
                  Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)‖
            = 2 * ‖Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
                Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))‖ := by
              rw [norm_mul, Complex.norm_real]
              norm_num
          _ ≤ 2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) :=
              mul_le_mul_of_nonneg_left (norm_placeTerm_le hp τ k) (by norm_num)
      calc ‖hline g τ‖ * ‖(-2 : ℂ) *
              ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
                Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)‖
          ≤ ‖hline g τ‖ * (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) :=
            mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ = (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) * ‖hline g τ‖ := by ring
    calc (∫ τ : ℝ, ‖hline g τ * ((-2 : ℂ) *
            ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
              Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))‖)
        ≤ ∫ τ : ℝ, (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) *
            ‖hline g τ‖ :=
          integral_mono_ae (hInt k).norm
            ((hline_integrable hg).norm.const_mul _)
            (ae_of_all _ hpoint_norm)
      _ = (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) *
            ∫ τ : ℝ, ‖hline g τ‖ := integral_const_mul _ _
  have hsummable_bound :
      Summable fun k : ℕ => (2 * (Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)) *
        ∫ τ : ℝ, ‖hline g τ‖ := by
    have h := summable_log_inv_mul hp
      (c := fun _ : ℕ => 2 * ∫ τ : ℝ, ‖hline g τ‖)
      (M := ‖2 * ∫ τ : ℝ, ‖hline g τ‖‖) (norm_nonneg _)
      (fun k => le_rfl)
    refine h.congr fun k => ?_
    ring
  have hsum : Summable fun k : ℕ => ∫ τ : ℝ, ‖hline g τ * ((-2 : ℂ) *
        ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))‖ :=
    Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun τ => norm_nonneg _) hnorm_bound hsummable_bound
  calc ∫ τ : ℝ, hline g τ * (placeDelay p τ : ℂ)
      = ∫ τ : ℝ, ∑' k : ℕ, hline g τ * ((-2 : ℂ) *
          ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) :=
        integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑' k : ℕ, ∫ τ : ℝ, hline g τ * ((-2 : ℂ) *
          ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            Real.cos (τ * ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) :=
        (integral_tsum_of_summable_integral_norm hInt hsum).symm
    _ = ∑' k : ℕ, -((2 * Real.pi : ℝ) : ℂ) *
          ((Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
              g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) :=
        tsum_congr fun k => integral_hline_mul_placeTerm hp hg k
    _ = -((2 * Real.pi : ℝ) : ℂ) *
          ((∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
              g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) := by
        rw [tsum_mul_left, ← Complex.ofReal_tsum]

/-- The pairing of the finite-place delay against `hline g`, for a test function
`g` and every `p ∈ S` satisfying `2 ≤ p`: the integral is `-2π` times the finite
sum over `p ∈ S` of the series
`∑' k, log p * (p ^ (k + 1))⁻¹ * (g ((k + 1) * log p) + g (-((k + 1) * log p)))`. -/
theorem integral_hline_mul_delay {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p)
    {g : ℝ → ℝ} (hg : IsTestFunction g) :
    ∫ τ : ℝ, hline g τ * (D_S S τ : ℂ) =
      -((2 * Real.pi : ℝ) : ℂ) *
        ((∑ p ∈ S, ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
          (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
            g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) := by
  have hpoint : ∀ τ : ℝ, hline g τ * (D_S S τ : ℂ) =
      ∑ p ∈ S, hline g τ * (placeDelay p τ : ℂ) := by
    intro τ
    rw [delay_eq_sum_placeDelay]
    push_cast
    rw [Finset.mul_sum]
  calc ∫ τ : ℝ, hline g τ * (D_S S τ : ℂ)
      = ∫ τ : ℝ, ∑ p ∈ S, hline g τ * (placeDelay p τ : ℂ) :=
        integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ p ∈ S, ∫ τ : ℝ, hline g τ * (placeDelay p τ : ℂ) :=
        integral_finsetSum S (fun p hp =>
          integrable_hline_mul_placeDelay (hS p hp) hg)
    _ = ∑ p ∈ S, -((2 * Real.pi : ℝ) : ℂ) *
          ((∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
              g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun p hp =>
          integral_hline_mul_placeDelay (hS p hp) hg
    _ = -((2 * Real.pi : ℝ) : ℂ) *
          ((∑ p ∈ S, ∑' k : ℕ, Real.log (p : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ *
            (g (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
              g (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast rfl

end GppFinitePlacePhase

#print axioms GppFinitePlacePhase.norm_uS
#print axioms GppFinitePlacePhase.hasDerivAt_uS
#print axioms GppFinitePlacePhase.integral_hline_mul_delay
