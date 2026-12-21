/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.CommStabLag

/-!
# Position–dilation commutator and `Q_lag` finite-step stabilization: summary

Collected statements (Heart's `36ed565`, Theorem 1 parts (1), (3) and the norm bound of (2)), on
`L²(ℝ)` with `T_p = T_{p,1/2}`, `(T_p f)(u) = p^{-1/2} f(u + log p)`, the position relation
`HasPos f g` (`f ∈ Dom(U)`, `U f = g`), `A_M = ∑_{p ≤ M} (log p) T_p (I − T_p)⁻¹` and
`P_M^lag = A_M + A_M^*`:

* `commutator`: `[T_p, U] f = (log p) T_p f` on `Dom(U)`;
* `domain_invariance`: `(I − T_p)⁻¹` and the product `R_M = ∏_{p ≤ M} (I − T_p)⁻¹` map `Dom(U)`
  to itself with `U R_M f = R_M (U − A_M) f`;
* `von_mangoldt_series`: `A_p f = ∑_{k ≥ 1} (log p) T_{p^k,1/2} f`;
* `norm_bound`: `‖P_M^lag‖ ≤ 2 ∑_{p ≤ M} log p / (p^{1/2} − 1)`;
* `stabilization`: if the autocorrelation of `f` vanishes for `|t| > L`, then
  `⟪f, P_{M'}^lag f⟫ = ⟪f, P_M^lag f⟫` for `M' ≥ M ≥ ⌊e^L⌋`;
* `limit_form`: for every bounded `H`, `⟪f, (H − P_M^lag) f⟫` is constant for `M ≥ ⌊e^L⌋`.
-/

noncomputable section

namespace GppCommStabSummary

open GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppCommStabLag
open scoped InnerProductSpace

/-- The position–dilation commutator `[T_{p,α}, U] = (log p) T_{p,α}` on `Dom(U)`. -/
theorem commutator (α : ℝ) (p : ℕ+) {f g : L2R} (h : HasPos f g) :
    HasPos (spread α p f) (spread α p g - (Real.log ((p : ℕ) : ℝ) : ℂ) • spread α p f) :=
  hasPos_spread α p h

/-- Domain invariance under the prime resolvents, with the exact commutator. -/
theorem domain_invariance (M : ℕ) {f g : L2R} (h : HasPos f g) :
    HasPos (Rl (primesUpTo M).toList f) (Rl (primesUpTo M).toList (g - AM M f)) :=
  hasPos_RM M h

/-- The von Mangoldt series for `A_p`. -/
theorem von_mangoldt_series {p : ℕ+} (hp : 1 < (p : ℕ)) (f : L2R) :
    HasSum (fun k : ℕ => (lg p : ℂ) • (spread (1 / 2) (p ^ (k + 1))) f) (A p f) :=
  hasSum_A_apply hp f

/-- The upper bound on the operator norm of `P_M^lag`. -/
theorem norm_bound (M : ℕ) :
    ‖PM M‖ ≤ 2 * ∑ p ∈ primesUpTo M, lg p / (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 1) :=
  norm_PM_le M

/-- Finite-step stabilization of the prime quadratic form. -/
theorem stabilization {L : ℝ} {f : L2R} (hf : AutoVanish L f) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') : ⟪f, PM M' f⟫_ℂ = ⟪f, PM M f⟫_ℂ :=
  inner_PM_stable hf hM hMM'

/-- The stabilized limit form `Q_∞`. -/
theorem limit_form {L : ℝ} {f : L2R} (hf : AutoVanish L f) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') (H : L2R →L[ℂ] L2R) :
    ⟪f, (H - PM M') f⟫_ℂ = ⟪f, (H - PM M) f⟫_ℂ :=
  inner_sub_PM_stable hf hM hMM' H

end GppCommStabSummary
