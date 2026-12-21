/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Injective

/-!
# `Φ_{g₁}`, layer 8: dense range of `T = Φ†` and the boundaries of the statement

* `Φ` is strictly injective (layer 7), hence `T = Φ†` has dense range in `ℓ²`.
* `‖g_n‖² = 1 / (2√2 n)`, so `‖Φ e_n‖ → 0` while `‖e_n‖ = 1`: `Φ` is not bounded
  below and is not an isometry, in particular not unitary.

Together with layer 4 (`‖Φ‖ ≤ √C`) and layer 6 (`Φ ∘ C_p = U_p ∘ Φ` and the adjoint
form `T ∘ U_p† = D_p ∘ T`), this is exactly the scope of the audited statement: a
bounded, strictly injective spread-dilation intertwiner. Decimation is recovered only
through the adjoint `T`, which has dense range.
-/

noncomputable section

namespace GppPhiG1Boundaries

open GppPhiG1Gram GppPhiG1Operator GppPhiG1Injective GppPhiG1Intertwine Filter

/-- `T = Φ†` has dense range, because `ker Φ = 0`. -/
theorem denseRange_T : DenseRange T := by
  have h1 : (T.range)ᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range]
    have : ContinuousLinearMap.adjoint T = Phi := rfl
    rw [this]
    rw [LinearMap.ker_eq_bot]
    exact Phi_injective
  have h2 : (T.range).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    exact h1
  have h3 : Dense ((T.range : Submodule ℂ L2seq) : Set L2seq) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr h2
  exact h3

/-- `‖g_n‖² = 1 / (2 √(2 n²))`. -/
theorem norm_gL_sq (n : ℕ+) :
    ‖gL n‖ ^ 2 = 1 / (2 * Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
  have h := inner_gL n n
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-- `‖Φ e_n‖ = ‖g_n‖`. -/
theorem norm_Phi_single (n : ℕ+) : ‖Phi (lp.single 2 n (1 : ℂ))‖ = ‖gL n‖ := by
  rw [Phi_single]

/-- `Φ` is not an isometry (hence not unitary). -/
theorem Phi_not_isometry : ¬ ∀ a : L2seq, ‖Phi a‖ = ‖a‖ := by
  intro h
  have h1 := h (lp.single 2 1 (1 : ℂ))
  rw [norm_Phi_single, lp.norm_single (by norm_num), norm_one] at h1
  have h2 := norm_gL_sq 1
  rw [h1] at h2
  have hs : (0 : ℝ) < Real.sqrt (((1 : ℕ+) : ℕ) ^ 2 + ((1 : ℕ+) : ℕ) ^ 2 : ℝ) := by
    apply Real.sqrt_pos.mpr
    norm_num
  have h3 : (1 : ℝ) < 2 * Real.sqrt (((1 : ℕ+) : ℕ) ^ 2 + ((1 : ℕ+) : ℕ) ^ 2 : ℝ) := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have e : (((1 : ℕ+) : ℕ) ^ 2 + ((1 : ℕ+) : ℕ) ^ 2 : ℝ) = 2 := by norm_num
    rw [e]
    linarith
  rw [one_pow, eq_div_iff (by positivity)] at h2
  linarith

/-- `Φ` is not bounded below: no `c > 0` has `c ‖a‖ ≤ ‖Φ a‖` for all `a`. -/
theorem Phi_not_bounded_below : ¬ ∃ c : ℝ, 0 < c ∧ ∀ a : L2seq, c * ‖a‖ ≤ ‖Phi a‖ := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2)
  set n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩ with hn
  have hnR : (1 / c ^ 2) < ((n : ℕ) : ℝ) := by
    have : (N : ℝ) < ((n : ℕ) : ℝ) := by
      simp [hn]
    linarith
  have h1 := h (lp.single 2 n (1 : ℂ))
  rw [norm_Phi_single, lp.norm_single (by norm_num), norm_one, mul_one] at h1
  have h2 : c ^ 2 ≤ ‖gL n‖ ^ 2 := pow_le_pow_left₀ hc.le h1 2
  rw [norm_gL_sq] at h2
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hs : ((n : ℕ) : ℝ) ≤ 2 * Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2) := by
    have : ((n : ℕ) : ℝ) ≤ Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith [Real.sqrt_nonneg (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2)]
  have h3 : 1 / (2 * Real.sqrt (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) ^ 2)) ≤ 1 / ((n : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hn0 hs
  have h4 : c ^ 2 ≤ 1 / ((n : ℕ) : ℝ) := h2.trans h3
  have hc2 : 0 < c ^ 2 := by positivity
  have h5 : 1 / c ^ 2 < ((n : ℕ) : ℝ) := hnR
  have h6 : c ^ 2 * ((n : ℕ) : ℝ) ≤ 1 := by
    rw [le_div_iff₀ hn0] at h4
    exact h4
  have h7 : 1 < c ^ 2 * ((n : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hc2] at h5
    linarith
  linarith

end GppPhiG1Boundaries
