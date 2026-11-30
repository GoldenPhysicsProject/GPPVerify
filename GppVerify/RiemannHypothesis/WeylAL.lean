/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code; statements from the GPT/D2 note §§2–4)
-/
import GppVerify.RiemannHypothesis.FormSandwichBN
import GppVerify.RiemannHypothesis.GrowthLawBN

/-!
# Weyl for `A_L = B_{L,N} − C_N* C_N`: the logarithmic growth law for the signed operator's form

On the width-`L` test domain `D = testDomain L` the form of the signed operator `A_L` is

  `q_A(g) = B_N(g) − ‖C_N g‖²`           (`ALform`).

At a cutoff admissible for `L` (`L < log(N + 1)`) it is the Weil form of the autocorrelation,
`q_A(g) = weilForm (g ⋆ g̃)` (`ALform_eq_weilForm`, from `weilForm_regrouped` and `normSq_CN`).

`B_N − q_A = ‖C_N g‖²` satisfies `0 ≤ ‖C_N g‖² ≤ t_N ‖g‖²` (`loewner_sandwich_CN`), so `|B_N − q_A| ≤ t_N ‖g‖²`
and the one-sided Weyl bound `mu_weyl_abs` gives, for every `n ≥ 1`, `|μ_n(A_L) − μ_n(B_N)| ≤ t_N`
(`abs_muRealAL_sub_le`; finiteness of `μ_n(B_N)` is `mu_ne_top`). With the growth law for `B_N`
(`bn_logGrowth`) and `LogGrowth.perturb`:

* **`AL_logGrowth`**: `μ_n(A_L) = log n + O(log log n)` and `μ_n(A_L) / log n → 1`, for every cutoff `N`.

* **`exists_pos_vector`** (finite negative index): `μ_n(A_L) → ∞`, so for some `n₀` every subspace of
  dimension `≥ n₀` contains a nonzero `g` with `q_A(g) > 0`. At an admissible cutoff this is a statement
  about the Weil form on width-`L` test functions.

`μ_n` are the R1 min–max values over subspaces of `D`; the identification with the eigenvalues of the
closed operator is route R2.
-/

open MeasureTheory GppMinMax GppHlow GppHup GppArithmeticReflection GppShiftPresentation GppLogWeyl
  GppGrowthLaw GppFormSandwich
open scoped ENNReal

noncomputable section

namespace GppWeylAL

variable {L : ℝ}

/-- The form of `A_L = B_{L,N} − C_N* C_N` on the test domain. -/
def ALform (L : ℝ) (N : ℕ) (g : testDomain L) : ℝ := BNform N g.1 - kCN L N g

/-- The R1 min–max values of `A_L`, as reals. -/
def muRealAL (L : ℝ) (N n : ℕ) : ℝ :=
  (mu ℝ (ALform L N) (fun g : testDomain L => autocorr g.1 0) n).toReal

/-- At a cutoff admissible for `L`, the form of `A_L` is the Weil form of the autocorrelation. -/
theorem ALform_eq_weilForm {N : ℕ} (hN : L < Real.log (N + 1)) (g : testDomain L) :
    ALform L N g = weilForm (autocorr g.1) := by
  obtain ⟨hf, hc, hs⟩ := mem_testDomain.1 g.2
  have h := weilForm_regrouped hf.continuous hc hs hN
  unfold ALform kCN BNform
  rw [normSq_CN N hf.continuous hc, h]

theorem BNform_sub_ALform (N : ℕ) (g : testDomain L) :
    BNform N g.1 - ALform L N g = kCN L N g := by
  unfold ALform; ring

theorem tN0_nonneg (N : ℕ) : 0 ≤ tN0 N := by
  unfold tN0
  refine Finset.sum_nonneg fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have h1 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have h2 : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  exact div_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

/-- `|B_N − q_A| ≤ t_N ‖g‖²`. -/
theorem abs_BNform_sub_ALform_le (N : ℕ) (g : testDomain L) :
    |BNform N g.1 - ALform L N g| ≤ tN0 N * autocorr g.1 0 := by
  rw [BNform_sub_ALform]
  have h := (loewner_sandwich_CN N (mem_testDomain.1 g.2).1 (mem_testDomain.1 g.2).2.1).2
  have h0 : 0 ≤ kCN L N g := by unfold kCN; positivity
  rw [abs_of_nonneg h0]
  exact h

/-- **Weyl for `A_L`, real form.** `|μ_n(A_L) − μ_n(B_N)| ≤ t_N` for every `n ≥ 1`. -/
theorem abs_muRealAL_sub_le (hL : 0 < L) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    |muRealAL L N n - muReal L N n| ≤ tN0 N := by
  have hW := mu_weyl_abs (𝕜 := ℝ) (q₁ := fun g : testDomain L => BNform N g.1)
    (q₂ := ALform L N) (N := fun g : testDomain L => autocorr g.1 0) (T := tN0 N)
    (fun g _ => abs_BNform_sub_ALform_le N g) (fun g hg => autocorr_pos L hg) n
  have hB := mu_ne_top hL N n hn
  have hA : mu ℝ (ALform L N) (fun g : testDomain L => autocorr g.1 0) n ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hB, ENNReal.ofReal_ne_top⟩) hW.1
  have hT : 0 ≤ tN0 N := tN0_nonneg N
  unfold muRealAL muReal
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, ENNReal.ofReal_ne_top⟩) hW.1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩) hW.2
  rw [ENNReal.toReal_add hB ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hT] at h1
  rw [ENNReal.toReal_add hA ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hT] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The logarithmic growth law for the signed operator's form.** For every cutoff `N`,
`μ_n(A_L) = log n + O(log log n)` and `μ_n(A_L) / log n → 1`. -/
theorem AL_logGrowth (hL : 0 < L) (N : ℕ) : LogGrowth (muRealAL L N) :=
  (bn_logGrowth hL N).perturb (tN0 N) fun _ hn => abs_muRealAL_sub_le hL N hn

/-- The min–max values of `A_L` are eventually positive: from `μ_n / log n → 1`. -/
theorem eventually_pos_muRealAL (hL : 0 < L) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < muRealAL L N n := by
  have h := (AL_logGrowth hL N).2
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max n₁ 2, fun n hn => ?_⟩
  have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (div_pos_iff_of_pos_right hlog).1 h1

/-- **`A_L` has finite negative index (R1 form).** For every width `L > 0` and cutoff `N` there is `n₀`
such that every subspace of the test domain of dimension at least `n₀` contains a nonzero `g` with
`q_A(g) > 0`; equivalently, no subspace of dimension `≥ n₀` is nonpositive for the form of `A_L`. At a
cutoff admissible for `L` the form is the Weil form (`ALform_eq_weilForm`). -/
theorem exists_pos_vector (hL : 0 < L) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ V : Submodule ℝ (testDomain L), n₀ ≤ Module.finrank ℝ V →
      ∃ f ∈ V, f ≠ 0 ∧ 0 < ALform L N f := by
  obtain ⟨n₀, hpos⟩ := eventually_pos_muRealAL hL N
  refine ⟨n₀, fun V hV => ?_⟩
  by_contra hcon
  push Not at hcon
  have hm := hpos _ hV
  have hle : mu ℝ (ALform L N) (fun g : testDomain L => autocorr g.1 0) (Module.finrank ℝ V) ≤ 0 := by
    refine (iInf_le _ (⟨V, rfl⟩ : Sub ℝ (testDomain L) (Module.finrank ℝ V))).trans ?_
    refine iSup_le fun f => ?_
    have h1 := hcon f.1 f.2.1 f.2.2
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 (autocorr_pos L f.2.2).le)]
  have h0 : mu ℝ (ALform L N) (fun g : testDomain L => autocorr g.1 0) (Module.finrank ℝ V) = 0 :=
    le_antisymm hle bot_le
  unfold muRealAL at hm
  rw [h0] at hm
  simp at hm

end GppWeylAL

#print axioms GppWeylAL.ALform_eq_weilForm
#print axioms GppWeylAL.abs_muRealAL_sub_le
#print axioms GppWeylAL.AL_logGrowth
#print axioms GppWeylAL.exists_pos_vector
