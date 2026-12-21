/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.AlphaHalfVanishing
import GppVerify.RiemannHypothesis.AlphaHalfSupercritical
import GppVerify.RiemannHypothesis.AlphaHalfCritical

/-!
# The sharp `α = 1/2` threshold for spread-to-flow intertwiners (summary)

Let `C_p : ℓ²(ℕ₊) → ℓ²(ℕ₊)`, `C_p e_m = e_{pm}`, and on `L²(ℝ)` let
`(T_{p,α} f)(u) = p^{-α} f(u + log p)`. For bounded `W : ℓ²(ℕ₊) → L²(ℝ)` with
`W C_p = T_{p,α} W` at **every prime** `p`:

1. `α < 1/2` (the unitary case `α = 0` and all `α < 0` included): `W = 0`
   (`GppAlphaHalfVanishing.intertwiner_eq_zero_of_lt_half`). In particular no nonzero isometry, and
   no unitary-translation intertwiner, exists below the threshold.
2. `α = 1/2` is the live boundary: `W = V ∘ Φ_{g₁}` is bounded with `‖W‖ ≤ √C`,
   `C = Γ(1/4)²/(4√π)` (numerically `√C ≈ 1.361644`), strictly injective, an intertwiner for
   every prime, and not Hilbert–Schmidt (`∑ ‖W e_n‖² = ∑ 1/(2√2 n) = ∞`); its columns are
   `(W e_n)(u) = e^{u/2} e^{-π n² e^{2u}}`.
3. `α > 1/2`: every `h ∈ L²(ℝ)` gives a bounded intertwiner `W_h`, `W_h e_n = n^{-α} τ_{log n} h`,
   which is Hilbert–Schmidt with `∑ ‖W_h e_n‖² = ‖h‖² ∑ n^{-2α}`.

Scope. This is the operator-theoretic threshold at its exact statement. It takes no zeros as
input, uses no zeta function, and does not assert `s = Δ`, Weil positivity, the pole-address `τ`
or the `e_corr` sewing-form identification.
-/

noncomputable section

namespace GppAlphaHalfSummary

open GppPhiG1Operator GppPhiG1Schur GppAlphaHalfShift

/-- **Subcritical case**: weight `α < 1/2` forces `W = 0`. -/
theorem subcritical {α : ℝ} (hα : α < 1 / 2) {W : L2seq →L[ℂ] L2R} (hW : IsIntertwiner α W) :
    W = 0 :=
  GppAlphaHalfVanishing.intertwiner_eq_zero_of_lt_half hα hW

/-- No isometric (in particular no unitary) intertwiner exists below the threshold. -/
theorem no_isometry_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ ∃ W : L2seq →L[ℂ] L2R, IsIntertwiner α W ∧ ∀ a : L2seq, ‖W a‖ = ‖a‖ := by
  rintro ⟨W, hW, hiso⟩
  have h0 := subcritical hα hW
  have h1 := hiso (e 1)
  rw [h0] at h1
  have h2 : ‖e 1‖ = 1 := by
    have h := GppAlphaHalfVanishing.norm_sq_sum_e {1}
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  simp [h2] at h1

/-- **Critical case**: the bounded, strictly injective, non-Hilbert–Schmidt intertwiner. -/
theorem critical :
    IsIntertwiner (1 / 2) GppAlphaHalfCritical.W ∧
      ‖GppAlphaHalfCritical.W‖ ≤ Real.sqrt schurC ∧
      schurC = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) ∧
      Function.Injective GppAlphaHalfCritical.W ∧
      ¬ Summable (fun n : ℕ+ => ‖GppAlphaHalfCritical.W (e n)‖ ^ 2) :=
  ⟨GppAlphaHalfCritical.W_isIntertwiner, GppAlphaHalfCritical.norm_W_le, rfl,
    GppAlphaHalfCritical.W_injective, GppAlphaHalfCritical.W_not_summable⟩

/-- **Supercritical case**: every `h ∈ L²(ℝ)` gives a Hilbert–Schmidt intertwiner. -/
theorem supercritical {α : ℝ} (hα : 1 / 2 < α) (h : L2R) :
    ∃ W : L2seq →L[ℂ] L2R, IsIntertwiner α W ∧ W (e 1) = h ∧
      HasSum (fun n : ℕ+ => ‖W (e n)‖ ^ 2)
        (‖h‖ ^ 2 * ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-2 * α)) := by
  obtain ⟨W, h1, h2, -, h4⟩ := GppAlphaHalfSupercritical.supercritical_exists hα h
  exact ⟨W, h1, h2, h4⟩

end GppAlphaHalfSummary
