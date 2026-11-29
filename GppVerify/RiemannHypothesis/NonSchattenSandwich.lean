/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from GPT/D2 note §3, audited by
Touchstone and Turbo)
-/
import GppVerify.RiemannHypothesis.LogWeylGrowth
import Mathlib.Analysis.PSeries

/-!
# The normalised two-space map is in no finite Schatten class (D2 note §3): the deduction

With `T_{L,N} = C_N B_{L,N}^{-1/2}` and `K_{L,N} = T* T`, the note proves the Loewner sandwich
`c_N B⁻¹ ≤ K ≤ t_N B⁻¹` and, by min–max, `c_N/μ_n ≤ λ_n(K) ≤ t_N/μ_n`. Combined with the growth law
`μ_n ≍ log n` (`LogWeylGrowth`), this file proves, from that eigenvalue sandwich:

* `λ_n(K) ≍ 1/log n` and `s_n(T) = √λ_n ≍ 1/√(log n)` (`sandwich_rate`, `singular_rate`);
* for every finite `r > 0`, `∑ λ_n^r` and `∑ s_n^r` diverge (`not_schatten_of_sandwich`), so neither `K`
  nor `T` lies in any Schatten class; in particular `T` is neither Hilbert–Schmidt nor trace class.

**Scope (PIN 2).** Unconditional for the `ζ` case as filed; for the fully shifted `F_θ` model
(`0 ≤ θ < 1/2`) the same deduction applies after its corresponding positive `B` cutoff is chosen.
The operator-theoretic inputs (the Loewner sandwich and its min–max consequence) are the hypothesis
`hsand`. No zero of `ζ` is used.
-/

open Filter Topology Asymptotics

noncomputable section

namespace GppLogWeyl

/-- Eventually `log n / 2 ≤ μ n ≤ 2 log n`, from the growth law. -/
theorem eventually_half_two {μ : ℕ → ℝ} (h : LogGrowth μ) :
    ∀ᶠ n : ℕ in atTop, Real.log n / 2 ≤ μ n ∧ μ n ≤ 2 * Real.log n := by
  have hI := h.2.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hI, eventually_gt_atTop 1] with n hn hn1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨h1, h2⟩ := hn
  rw [lt_div_iff₀ hlog] at h1
  rw [div_lt_iff₀ hlog] at h2
  constructor <;> linarith

/-- **§3 sandwich, the two-sided `1/log n` rate.** If `c/μ_n ≤ λ_n ≤ t/μ_n` with `c, t > 0` and `μ`
has the growth law, then eventually `c/(2 log n) ≤ λ_n ≤ 2t/log n`. -/
theorem sandwich_rate {μ lam : ℕ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hμ : LogGrowth μ)
    (hsand : ∀ n : ℕ, 1 ≤ n → c / μ n ≤ lam n ∧ lam n ≤ t / μ n) :
    ∀ᶠ n : ℕ in atTop, c / (2 * Real.log n) ≤ lam n ∧ lam n ≤ 2 * t / Real.log n := by
  filter_upwards [eventually_half_two hμ, eventually_gt_atTop 1] with n hn hn1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨hlo, hhi⟩ := hn
  have hμpos : 0 < μ n := by linarith
  obtain ⟨hs1, hs2⟩ := hsand n (by omega)
  constructor
  · calc c / (2 * Real.log n) ≤ c / μ n := div_le_div_of_nonneg_left hc.le hμpos hhi
      _ ≤ lam n := hs1
  · calc lam n ≤ t / μ n := hs2
      _ ≤ t / (Real.log n / 2) := div_le_div_of_nonneg_left ht.le (by positivity) hlo
      _ = 2 * t / Real.log n := by field_simp

/-- The `r`-th powers of a sequence bounded below by `c/(2 log n)` are not summable, for `r > 0`. -/
theorem not_summable_rpow_of_lower {lam : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ᶠ n : ℕ in atTop, c / (2 * Real.log n) ≤ lam n) :
    ¬ Summable (fun n : ℕ => lam n ^ r) := by
  intro hsum
  have hlit := isLittleO_log_rpow_rpow_atTop r (s := 1) one_pos
  have hK : 0 < (c / 2) ^ r := by positivity
  have hev := hlit.def hK
  have hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ lam n ^ r := by
    filter_upwards [hlow, eventually_gt_atTop 1] with n hn hn1
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    exact Real.rpow_nonneg (le_trans (by positivity) hn) r
  have hdom : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n ≤ lam n ^ r := by
    have hev' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
    filter_upwards [hlow, eventually_gt_atTop 1, hev'] with n hn hn1 hn3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have h1 : (c / (2 * Real.log n)) ^ r ≤ lam n ^ r :=
      Real.rpow_le_rpow (by positivity) hn hr.le
    have h2 : (c / (2 * Real.log n)) ^ r = (c / 2) ^ r / (Real.log n) ^ r := by
      rw [show c / (2 * Real.log n) = (c / 2) / Real.log n by field_simp,
        Real.div_rpow (by positivity) hlog.le]
    have h3 : ‖Real.log n ^ r‖ ≤ (c / 2) ^ r * ‖(n : ℝ) ^ (1 : ℝ)‖ := hn3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le r), Real.rpow_one,
      Real.norm_of_nonneg hn0.le] at h3
    have hlr : 0 < Real.log n ^ r := Real.rpow_pos_of_pos hlog r
    calc (1 : ℝ) / n ≤ (c / 2) ^ r / Real.log n ^ r := by
          rw [div_le_div_iff₀ hn0 hlr]; nlinarith
      _ = (c / (2 * Real.log n)) ^ r := h2.symm
      _ ≤ lam n ^ r := h1
  have hsum' : Summable (fun n : ℕ => (1 : ℝ) / n) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => lam n ^ r) hsum ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hdom] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    exact hn
  have h := (Real.summable_one_div_nat_rpow (p := 1)).1 (by simpa using hsum')
  exact lt_irrefl _ h

/-- Eventually `√c / √(2 log n) ≤ √(lam n) ≤ √(2t) / √(log n)`: the singular values `s_n = √λ_n`
decay like `1/√(log n)`. -/
theorem singular_rate {mu lam : ℕ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hμ : LogGrowth mu)
    (hsand : ∀ n : ℕ, 1 ≤ n → c / mu n ≤ lam n ∧ lam n ≤ t / mu n) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt c / Real.sqrt (2 * Real.log n) ≤ Real.sqrt (lam n) ∧
      Real.sqrt (lam n) ≤ Real.sqrt (2 * t) / Real.sqrt (Real.log n) := by
  filter_upwards [sandwich_rate hc ht hμ hsand, eventually_gt_atTop 1] with n hn hn1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨h1, h2⟩ := hn
  constructor
  · rw [← Real.sqrt_div hc.le]
    exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt h2

/-- **§3 deduction: no finite Schatten class.** Let `lam_n = λ_n(K)` be sandwiched,
`c/μ_n ≤ λ_n ≤ t/μ_n`, between the constants `0 < c`, `0 < t` and an eigenvalue sequence `μ` with the
growth law `μ_n = log n + O(log log n)`, `μ_n / log n → 1`. Then
* `λ_n ≍ 1/log n` and `s_n = √λ_n ≍ 1/√(log n)` (`sandwich_rate`, `singular_rate`), and
* for every finite `r > 0`, neither `∑ λ_n^r` nor `∑ s_n^r` converges: the sequences `λ(K)` and
  `s(T)` lie in no Schatten class `S_r`, in particular not in Hilbert–Schmidt (`r = 2` for `s`) or
  trace class (`r = 1` for `s`).

This is the deduction from the sandwich. The sandwich `c/μ_n ≤ λ_n ≤ t/μ_n` is the min–max
consequence of the Loewner bounds `c B⁻¹ ≤ K ≤ t B⁻¹` for the concrete operators
`K_{L,N} = B^{-1/2} C_N* C_N B^{-1/2}`, with `c = c_N`, `t = t_N` from the note's §3; it is the
hypothesis `hsand`.

**Scope (PIN 2).** The conclusion is unconditional for the `ζ` case as filed. For the fully shifted
`F_θ` two-species model, `0 ≤ θ < 1/2`, the same deduction applies **after its corresponding positive
`B` cutoff has been chosen**: the hypotheses (`0 < c`, `0 < t`, the sandwich, and the growth law of
the shifted `B`) are those of that chosen cutoff, and nothing here supplies them. -/
theorem not_schatten_of_sandwich {mu lam : ℕ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hμ : LogGrowth mu)
    (hsand : ∀ n : ℕ, 1 ≤ n → c / mu n ≤ lam n ∧ lam n ≤ t / mu n) :
    (∀ᶠ n : ℕ in atTop, c / (2 * Real.log n) ≤ lam n ∧ lam n ≤ 2 * t / Real.log n) ∧
    (∀ r : ℝ, 0 < r → ¬ Summable (fun n : ℕ => lam n ^ r)) ∧
    (∀ r : ℝ, 0 < r → ¬ Summable (fun n : ℕ => Real.sqrt (lam n) ^ r)) := by
  have hrate := sandwich_rate hc ht hμ hsand
  refine ⟨hrate, fun r hr => ?_, fun r hr => ?_⟩
  · exact not_summable_rpow_of_lower hc hr (hrate.mono fun n hn => hn.1)
  · intro hs
    have h0 := not_summable_rpow_of_lower hc (half_pos hr) (hrate.mono fun n hn => hn.1)
    apply h0
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => Real.sqrt (lam n) ^ r) hs ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hrate, eventually_gt_atTop 1] with n hn hn1
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hlam : 0 ≤ lam n := le_trans (by positivity) hn.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlam _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlam]
    apply le_of_eq
    congr 1
    ring

end GppLogWeyl

#print axioms GppLogWeyl.sandwich_rate
#print axioms GppLogWeyl.singular_rate
#print axioms GppLogWeyl.not_schatten_of_sandwich
