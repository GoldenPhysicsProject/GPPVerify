/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.PhiG1Boundaries
import GppVerify.RiemannHypothesis.PhiG1AdjointFormula

/-!
# `Φ_{g₁}`: the bounded, strictly injective spread-dilation intertwiner (summary)

On `H = L²((0,∞), dx)` let `g_n(x) = e^{-π n² x²} = (U_n g₁)(x)` with `(U_p g)(x) = g(p x)`,
and let `Φ : ℓ²(ℕ₊) → H` be the operator with `Φ e_n = g_n` (built concretely as the adjoint
of the analysis operator `T h = (⟪g_n, h⟫)_n`). The layered modules `PhiG1Gram`,
`PhiG1Schur`, `PhiG1SchurFinite`, `PhiG1Norm`, `PhiG1Operator`, `PhiG1Dilation`,
`PhiG1Intertwine`, `PhiG1Injective`, `PhiG1Boundaries` and `PhiG1AdjointFormula` prove:

* the Gram identity `⟪g_m, g_n⟫ = 1 / (2 √(m² + n²))`;
* the Schur row-sum bound `∑_n G_{m,n} n^{-1/2} ≤ C m^{-1/2}` with the exact constant
  `C = Γ(1/4)² / (4 √π)`, and hence `‖Φ‖ ≤ √C`;
* strict injectivity of `Φ`;
* for every positive integer `p`, `Φ ∘ C_p = U_p ∘ Φ` (`C_p e_m = e_{pm}` the spread), and
  the adjoint form `T ∘ U_p† = D_p ∘ T` (`(D_p a)(n) = a(p n)` the decimation), with
  `U_p† h = p⁻¹ h(·/p)`.

Scope. `Φ` is a bounded, strictly injective spread-dilation intertwiner, with these exact
boundaries: `Φ` is not unitary (not an isometry), is not bounded below (`‖Φ e_n‖² = 1/(2√2 n) → 0`), and is not the `e_corr`
correspondence. Decimation `D_p` is recovered only through the adjoint `T = Φ†`, which has
dense range because `ker Φ = 0`. No zeros are taken as input and `F_θ` is untouched.
-/

noncomputable section

namespace GppPhiG1Summary

open GppPhiG1Gram GppPhiG1Schur GppPhiG1Operator GppPhiG1Dilation GppPhiG1Intertwine
  GppPhiG1Injective GppPhiG1Boundaries GppPhiG1AdjointFormula

/-- The packaged statement: boundedness with the exact Schur constant, strict injectivity,
`Φ e_n = g_n`, the two intertwinings for every positive integer `p`, the concrete adjoint of
the dilation, dense range of `T = Φ†`, and the two boundary facts. -/
theorem phiG1_summary :
    ‖Phi‖ ≤ Real.sqrt schurC ∧
    schurC = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) ∧
    Function.Injective Phi ∧
    (∀ n : ℕ+, Phi (lp.single 2 n (1 : ℂ)) = gL n) ∧
    (∀ p : ℕ+, Phi.comp (C p) = (U p).comp Phi) ∧
    (∀ p : ℕ+, T.comp (ContinuousLinearMap.adjoint (U p)) = (D p).comp T) ∧
    (∀ p : ℕ+, ContinuousLinearMap.adjoint (U p) =
      ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • Ugen (inv_pos.mpr (posR p))) ∧
    DenseRange T ∧
    (¬ ∀ a : L2seq, ‖Phi a‖ = ‖a‖) ∧
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ a : L2seq, c * ‖a‖ ≤ ‖Phi a‖) :=
  ⟨norm_Phi_le, rfl, Phi_injective, Phi_single, Phi_comp_C, T_comp_U_adjoint, U_adjoint,
    denseRange_T, Phi_not_isometry, Phi_not_bounded_below⟩

end GppPhiG1Summary
