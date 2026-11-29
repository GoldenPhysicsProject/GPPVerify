/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from GPT/D2 note §§2–4, audited by
Touchstone and Turbo)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The logarithmic Weyl law: the deduction (D2 note §2)

For the positive eigenvalues `μ₁ ≤ μ₂ ≤ ⋯` of `B_{L,N}`, the note proves, with `D_L = |C_∞| + 4 sinh(L/2)`
and `a(λ) = Re ψ(1/4 + iλ/2) − ψ(1/4)`: for every `R > 0`,
`μ_n ≥ a(R)(1 − L R/(π n)) − D_L`, and `μ_n ≤ log n + O_{L,N}(1)`.

This file proves the **deduction** from those estimates:

* `lower_bound_of_estimates`: with `a(R) ≥ log R − A`, the choice `R = π n/(L log(n+1))` gives
  `μ_n ≥ log n − log log n − K`;
* `logGrowth_of_estimates`: together with the upper bound, `μ_n = log n + O(log log n)` and
  `μ_n / log n → 1` (`LogGrowth`);
* `LogGrowth.perturb` (**the `A_L` clause, as pinned**): a sequence within a constant of one with the
  growth law has the growth law. The note's sentence is that the full signed operator
  `A_L = B_{L,N} − C_N* C_N`, a bounded perturbation, "satisfies the same leading and secondary growth
  estimate", i.e. the boxed conclusion `μ_n = log n + O(log log n)`, `μ_n / log n → 1`. The all-`R`
  lower bound is not asserted for `A_L`.

The estimates themselves (the time-band Hilbert–Schmidt estimate with the Fourier tail, the digamma
asymptotics `a(λ) = log|λ| + O(1)`, the sine-subspace min–max upper bound, and Weyl's inequality for
the bounded perturbation) concern the concrete unbounded operator and are the hypotheses of these
theorems. No zero of `ζ` is used.
-/

open Filter Topology Asymptotics

noncomputable section

namespace GppLogWeyl

/-- The growth law `μ_n = log n + O(log log n)` together with `μ_n / log n → 1`. -/
def LogGrowth (μ : ℕ → ℝ) : Prop :=
  (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |μ n - Real.log n| ≤ C * Real.log (Real.log n)) ∧
    Tendsto (fun n : ℕ => μ n / Real.log n) atTop (𝓝 1)

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_loglog_atTop : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

theorem tendsto_loglog_div : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_nat
  have := h.tendsto_div_nhds_zero
  simpa [Function.comp_def] using this

/-- From a two-sided bound `|μ n − log n| ≤ C log log n` (eventually), the ratio tends to `1`. -/
theorem tendsto_ratio_of_bound {μ : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → |μ n - Real.log n| ≤ C * Real.log (Real.log n)) :
    Tendsto (fun n : ℕ => μ n / Real.log n) atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => (μ n - Real.log n) / Real.log n) atTop (𝓝 0) := by
    have hC : Tendsto (fun n : ℕ => C * (Real.log (Real.log n) / Real.log n)) atTop (𝓝 0) := by
      simpa using tendsto_loglog_div.const_mul C
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with n hn hn1
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog]
    calc |μ n - Real.log n| / Real.log n ≤ C * Real.log (Real.log n) / Real.log n :=
          div_le_div_of_nonneg_right (h n hn) hlog.le
      _ = C * (Real.log (Real.log n) / Real.log n) := by ring
  have : Tendsto (fun n : ℕ => (μ n - Real.log n) / Real.log n + 1) atTop (𝓝 (0 + 1)) :=
    hz.add_const 1
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  field_simp
  ring

/-- **PIN 1 (the `A_L` clause), the bounded-perturbation form.** If `ν` differs from a sequence with
the growth law by at most a constant, `ν` has the same leading and secondary growth law. This is the
reading of the note's sentence that `A_L = B − C*C`, a bounded perturbation, "satisfies the same
leading and secondary growth estimate": the boxed conclusion `ν_n = log n + O(log log n)`,
`ν_n / log n → 1`; the all-`R` lower bound is not asserted for `ν`. -/
theorem LogGrowth.perturb {μ ν : ℕ → ℝ} (h : LogGrowth μ) (T : ℝ)
    (hT : ∀ n : ℕ, 1 ≤ n → |ν n - μ n| ≤ T) : LogGrowth ν := by
  obtain ⟨⟨C, N, hC⟩, -⟩ := h
  have hb : ∃ C' : ℝ, ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      |ν n - Real.log n| ≤ C' * Real.log (Real.log n) := by
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (tendsto_loglog_atTop.eventually_ge_atTop (1 : ℝ))
    refine ⟨|C| + |T|, max (max N N2) 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (by norm_num) (le_trans (le_max_right _ _) hn)
    have hlog : 1 ≤ Real.log (Real.log n) := hN2 n hn2
    have h1 := hC n hnN
    have h2 := hT n hn1
    calc |ν n - Real.log n| ≤ |ν n - μ n| + |μ n - Real.log n| := by
          have := abs_add_le (ν n - μ n) (μ n - Real.log n); simpa using this
      _ ≤ |T| + C * Real.log (Real.log n) := add_le_add (h2.trans (le_abs_self T)) h1
      _ ≤ |T| * Real.log (Real.log n) + |C| * Real.log (Real.log n) := by
          gcongr
          · nlinarith [abs_nonneg T]
          · exact le_abs_self C
      _ = (|C| + |T|) * Real.log (Real.log n) := by ring
  obtain ⟨C', N', hC'⟩ := hb
  exact ⟨⟨C', N', hC'⟩, tendsto_ratio_of_bound hC'⟩

theorem log_succ_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by nlinarith
  calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) this
    _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num

theorem eventually_log_succ_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ c * n := by
  have h := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have h2 := h.def (c := c / 2) (by positivity)
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_def, id] at hn
  have hnn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnn] at hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc Real.log ((n : ℝ) + 1) ≤ |Real.log ((n : ℝ) + 1)| := le_abs_self _
    _ ≤ c / 2 * ((n : ℝ) + 1) := hn
    _ ≤ c * n := by nlinarith

/-- **§2 lower bound, the deduction.** From the all-`R` bound `μ_n ≥ a(R)(1 − LR/(πn)) − D` and
`a(R) ≥ log R − A`, taking `R = πn/(L log(n+1))` gives `μ_n ≥ log n − log log n − K`. -/
theorem lower_bound_of_estimates {L : ℝ} (hL : 0 < L) {a : ℝ → ℝ} {A D : ℝ} {μ : ℕ → ℝ}
    (hlow : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R → a R * (1 - L * R / (Real.pi * n)) - D ≤ μ n)
    (ha : ∀ R : ℝ, 1 ≤ R → Real.log R - A ≤ a R) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log n - Real.log (Real.log n) - K ≤ μ n := by
  set c : ℝ := Real.log (Real.pi / L) - A with hc
  refine ⟨1 + 2 * |c| + D + Real.log 2, ?_⟩
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (eventually_log_succ_le (c := Real.pi / L) (by positivity))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (tendsto_log_nat.eventually_ge_atTop (1 : ℝ))
  refine ⟨max (max N1 N2) 2, fun n hn => ?_⟩
  have h1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 1 ≤ Real.log n := hN2 n h2
  set ℓ : ℝ := Real.log ((n : ℝ) + 1) with hℓ
  have hℓ1 : 1 ≤ ℓ := hlogn.trans (Real.log_le_log hnpos (by linarith))
  have hℓpos : 0 < ℓ := by linarith
  have hlogle : Real.log n ≤ ℓ := Real.log_le_log hnpos (by linarith)
  set R : ℝ := Real.pi * n / (L * ℓ) with hR
  have hRpos : 0 < R := by positivity
  have hR1 : 1 ≤ R := by
    have := hN1 n h1
    rw [hR, le_div_iff₀ (by positivity)]
    have h3 : ℓ ≤ Real.pi / L * n := this
    calc 1 * (L * ℓ) = L * ℓ := by ring
      _ ≤ L * (Real.pi / L * n) := by gcongr
      _ = Real.pi * n := by field_simp
  have hLR : L * R / (Real.pi * n) = 1 / ℓ := by
    rw [hR]; field_simp
  have hlow' := hlow n (by omega) R hRpos
  rw [hLR] at hlow'
  have hfac : 0 ≤ 1 - 1 / ℓ := by
    rw [sub_nonneg, div_le_one hℓpos]; exact hℓ1
  have haR := ha R hR1
  have hlogR : Real.log R = Real.log (Real.pi / L) + Real.log n - Real.log ℓ := by
    rw [hR]
    have : Real.pi * n / (L * ℓ) = (Real.pi / L) * n / ℓ := by field_simp
    rw [this, Real.log_div (by positivity) hℓpos.ne', Real.log_mul (by positivity) hnpos.ne']
  have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  have hlower : (Real.log R - A) * (1 - 1 / ℓ) ≤ a R * (1 - 1 / ℓ) :=
    mul_le_mul_of_nonneg_right haR hfac
  have hq : (Real.log R - A) / ℓ ≤ 1 + |c| := by
    rw [div_le_iff₀ hℓpos]
    have : Real.log R - A ≤ ℓ + |c| := by
      rw [hlogR]
      have := le_abs_self c
      linarith
    nlinarith [abs_nonneg c]
  have hmain : (Real.log R - A) * (1 - 1 / ℓ) = (Real.log R - A) - (Real.log R - A) / ℓ := by
    field_simp
  have hℓlog : Real.log ℓ ≤ Real.log 2 + Real.log (Real.log n) := by
    have h := log_succ_le_two_mul_log hn2
    rw [← hℓ] at h
    calc Real.log ℓ ≤ Real.log (2 * Real.log n) := Real.log_le_log hℓpos h
      _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
  have := neg_abs_le c
  rw [hlogR] at hmain hq
  nlinarith [abs_nonneg c, le_abs_self c]

/-- **§2, the deduction.** Given the all-`R` lower bound, `a(R) ≥ log R − A`, and the upper bound
`μ_n ≤ log n + E`, the eigenvalue sequence satisfies `μ_n = log n + O(log log n)` and
`μ_n / log n → 1`.

The three inputs are the analytic content of the note's §2 for the concrete operator `B_{L,N}`
(the time-band Hilbert–Schmidt estimate with the Fourier tail, `a(λ) = log|λ| + O(1)`, and the sine
min–max upper bound); this theorem is the deduction from them. -/
theorem logGrowth_of_estimates {L : ℝ} (hL : 0 < L) {a : ℝ → ℝ} {A D E : ℝ} {μ : ℕ → ℝ}
    (hlow : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R → a R * (1 - L * R / (Real.pi * n)) - D ≤ μ n)
    (ha : ∀ R : ℝ, 1 ≤ R → Real.log R - A ≤ a R)
    (hup : ∀ n : ℕ, 2 ≤ n → μ n ≤ Real.log n + E) : LogGrowth μ := by
  obtain ⟨K, N, hK⟩ := lower_bound_of_estimates hL hlow ha
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (tendsto_loglog_atTop.eventually_ge_atTop (1 : ℝ))
  have hb : ∃ C : ℝ, ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      |μ n - Real.log n| ≤ C * Real.log (Real.log n) := by
    refine ⟨|E| + |K| + 1, max (max N N2) 2, fun n hn => ?_⟩
    have h1 : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have h2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hll : 1 ≤ Real.log (Real.log n) := hN2 n h2
    have hl := hK n h1
    have hu := hup n hn2
    rw [abs_le]
    have hK1 : |K| ≤ |K| * Real.log (Real.log n) := by
      nlinarith [abs_nonneg K]
    have hE1 : |E| ≤ |E| * Real.log (Real.log n) := by
      nlinarith [abs_nonneg E]
    have hK2 := le_abs_self K
    have hE0 : 0 ≤ |E| * Real.log (Real.log n) := mul_nonneg (abs_nonneg E) (by linarith)
    have hE2 := le_abs_self E
    constructor
    · nlinarith [abs_nonneg E, abs_nonneg K]
    · nlinarith [abs_nonneg E, abs_nonneg K]
  obtain ⟨C, N', hC⟩ := hb
  exact ⟨⟨C, N', hC⟩, tendsto_ratio_of_bound hC⟩

end GppLogWeyl

#print axioms GppLogWeyl.LogGrowth.perturb
#print axioms GppLogWeyl.lower_bound_of_estimates
#print axioms GppLogWeyl.logGrowth_of_estimates
