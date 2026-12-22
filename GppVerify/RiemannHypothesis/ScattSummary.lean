/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude)
-/
import GppVerify.RiemannHypothesis.ScattProduct

/-!
# Prime scattering identity: summary

Collected statements (Heart's `251cb0c`, Theorems 1–2, operator-algebra part), on `L²(ℝ)` with
`T_p = T_{p,1/2}`, `T_p^* = adjoint T_p`, `R_p = (I − T_p)⁻¹`, `A_p = (log p)(R_p − I)`,
`P_p = A_p + A_p^*`, `S_p = (I − T_p^*)(I − T_p)⁻¹`, and the position relation `HasPos f g`
(`f ∈ Dom(U)`, `U f = g`).

**Theorem A (single prime, `1 < p`).**

* `normal`: `T_p^* T_p = T_p T_p^* = p⁻¹ I`;
* `unitary`: `S_p` is unitary;
* `cayley`: `K_p = (I − Re T_p)⁻¹ Im T_p` is self-adjoint, `‖(I − Re T_p)⁻¹‖ ≤ (1 − p^{-1/2})⁻¹`,
  and `S_p = (I + iK_p)(I − iK_p)⁻¹` with `(I − iK_p)⁻¹ = R_p (I − Re T_p)`;
* `wigner_smith`: `HasPos f g → HasPos (S_p f) (S_p (g − P_p f))`, i.e. `S_p^* U S_p = U − P_p`
  on `Dom(U)`;
* `domain_iff`: `f ∈ Dom(U) ⇔ S_p f ∈ Dom(U)`.

**Theorem B (finite product over the primes `p ≤ M`).**

* `commute`: the `S_p` commute with one another and with every `A_q`, `A_q^*`;
* `product_unitary`: `S_M^{pr} = ∏ S_p` is unitary;
* `vacuum_intertwining`: `S_M^{pr} (E_M)^* = E_M` for `E_M = ∏ (I − T_p)⁻¹`;
* `product_wigner_smith`: `HasPos f g → HasPos (S_M^{pr} f) (S_M^{pr} (g − P_M^{lag} f))`;
* `quadratic_form`: `⟪S_M^{pr} f, U S_M^{pr} f⟫ − ⟪f, U f⟫ = −⟪f, P_M^{lag} f⟫`;
* `stabilization`: when the autocorrelation of `f` vanishes beyond `L`, the left side is
  independent of `M` for `M ≥ ⌊e^L⌋`.

The Fourier multiplier of `S_p`, the archimedean factor `S_arch` with `ĥ` and `H_arch`, the full
identity `S_M^* U S_M − U = H_arch − P_M^{lag}`, and the causality equivalence are separate lanes.
-/

noncomputable section

namespace GppScattSummary

open GppAlphaHalfShift GppCommStabPosition GppCommStabResolvent GppCommStabLag GppScattAdjoint
  GppScattCayley GppScattTimeDelay GppScattProduct
open scoped InnerProductSpace

/-- `T_p` is normal: `T_p^* T_p = T_p T_p^* = p⁻¹ I`. -/
theorem normal (p : ℕ+) :
    Ts p * T p = ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L2R →L[ℂ] L2R) ∧
      T p * Ts p = ((((p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L2R →L[ℂ] L2R) :=
  ⟨Ts_mul_T p, T_mul_Ts p⟩

/-- `S_p` is unitary. -/
theorem unitary {p : ℕ+} (hp : 1 < (p : ℕ)) :
    ContinuousLinearMap.adjoint (S p) * S p = 1 ∧ S p * ContinuousLinearMap.adjoint (S p) = 1 :=
  S_unitary hp

/-- Cayley form of `S_p`. -/
theorem cayley {p : ℕ+} (hp : 1 < (p : ℕ)) :
    ContinuousLinearMap.adjoint (K p) = K p ∧ ‖Q p‖ ≤ (1 - ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ∧
      (1 - Complex.I • K p) * Cinv p = 1 ∧ Cinv p * (1 - Complex.I • K p) = 1 ∧
      S p = (1 + Complex.I • K p) * Cinv p :=
  ⟨K_adjoint hp, norm_Q_le hp, one_sub_iK_mul_Cinv hp, Cinv_mul_one_sub_iK hp, S_cayley hp⟩

/-- Wigner–Smith identity in relation form. -/
theorem wigner_smith' {p : ℕ+} (hp : 1 < (p : ℕ)) {f g : L2R} (h : HasPos f g) :
    HasPos (S p f) (S p (g - (A p + ContinuousLinearMap.adjoint (A p)) f)) :=
  wigner_smith hp h

/-- `S_p` maps `Dom(U)` onto `Dom(U)`. -/
theorem domain_iff {p : ℕ+} (hp : 1 < (p : ℕ)) (f : L2R) :
    (∃ g, HasPos f g) ↔ ∃ y, HasPos (S p f) y :=
  S_dom_iff hp f

/-- The `S_q` commute with the `S_p`, `A_p` and `A_p^*`. -/
theorem commute {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ)) :
    Commute (S p) (S q) ∧ Commute (S q) (A p) ∧
      Commute (S q) (ContinuousLinearMap.adjoint (A p)) :=
  ⟨S_comm hp hq, S_A_comm hp hq, S_adjoint_A_comm hp hq⟩

/-- `S_M^{pr}` is unitary. -/
theorem product_unitary (M : ℕ) :
    ContinuousLinearMap.adjoint (SM M) * SM M = 1 ∧
      SM M * ContinuousLinearMap.adjoint (SM M) = 1 :=
  SM_unitary M

/-- Prime vacuum intertwining `S_M^{pr} (E_M)^* = E_M`. -/
theorem vacuum_intertwining (M : ℕ) : SM M * ContinuousLinearMap.adjoint (EM M) = EM M :=
  SM_mul_adjoint_EM M

/-- Finite-product Wigner–Smith identity. -/
theorem product_wigner_smith (M : ℕ) {f g : L2R} (h : HasPos f g) :
    HasPos (SM M f) (SM M (g - PM M f)) :=
  wigner_smith_SM M h

/-- `⟪S_M f, U S_M f⟫ − ⟪f, U f⟫ = −⟪f, P_M f⟫`. -/
theorem quadratic_form (M : ℕ) {f g y : L2R} (h : HasPos f g) (hy : HasPos (SM M f) y) :
    ⟪SM M f, y⟫_ℂ - ⟪f, g⟫_ℂ = -⟪f, PM M f⟫_ℂ :=
  inner_SM_sub M h hy

/-- Stabilization of the quadratic-form increment. -/
theorem stabilization {L : ℝ} {f g : L2R} (hf : AutoVanish L f) (h : HasPos f g) {M M' : ℕ}
    (hM : ⌊Real.exp L⌋₊ ≤ M) (hMM' : M ≤ M') {y y' : L2R} (hy : HasPos (SM M f) y)
    (hy' : HasPos (SM M' f) y') :
    ⟪SM M' f, y'⟫_ℂ - ⟪f, g⟫_ℂ = ⟪SM M f, y⟫_ℂ - ⟪f, g⟫_ℂ :=
  inner_SM_stable hf h hM hMM' hy hy'

end GppScattSummary
