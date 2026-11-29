/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code)
-/
import GppVerify.RiemannHypothesis.CesaroAbelState

/-!
# The off-line Abel–Cesàro limit is a hyperbolic pair

`CesaroAbelState` proves that for every finite exponent family the Abel–Cesàro form
tends, as `ε → 0⁺`, to the shadow selection
`2 · Σ_{i,j : ᾱᵢ + αⱼ = 0} c̄ᵢ dⱼ` (`tendsto_abelForm`), and that on the critical line
(`Re αᵢ = 0`) the limit of `⟨F, F⟩_ε` is a nonnegative real
(`abelForm_limit_self_nonneg_onLine`). This file records what the same selection rule
gives for a character OFF the line, `Re α ≠ 0`.

* `tendsto_single_offline` (**PROVED**): a single off-line character has Abel–Cesàro
  self-form tending to `0` — each off-line mode alone has zero limit norm.
* `tendsto_hyperbolic` (**PROVED**): the pair `F = c · e^{αu} + d · e^{−ᾱu}` (a character
  and its shadow partner, `Re α ≠ 0`) has `⟨F, F⟩_ε → 4 · Re (c̄ d)`.
* `hyperbolic_pair_indefinite` (**PROVED**): the limit takes the value `4` at
  `(c, d) = (1, 1)` and `−4` at `(1, −1)`, so the limit form on the pair is indefinite,
  of signature `(1, 1)`; it is neither positive semidefinite nor negative semidefinite.

Reading: positivity of the Abel–Cesàro limit is what holds on the critical line, and the
off-line sector can enter the limit only through shadow-paired characters, where the form
has signature `(1, 1)`. This is the algebraic shape of the obstruction any proposed
positivity witness has to avoid. The statements are about the rational limit formula of
`tendsto_abelForm` (no strip hypothesis); they say nothing about whether an off-line zero
exists, and `WeilIsGram` / `HPsi` stay open.
-/

namespace GppCesaroHyperbolic

open GppCesaroAbel Complex Filter Topology ComplexConjugate

/-- A character with nonzero real part is never its own shadow partner: `ᾱ + α ≠ 0`. -/
private theorem conj_add_ne_zero {α : ℂ} (hα : α.re ≠ 0) : conj α + α ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h'
  exact hα (by linarith)

/-- Likewise `−α + −ᾱ ≠ 0` for a character with nonzero real part. -/
private theorem neg_add_neg_ne_zero {α : ℂ} (hα : α.re ≠ 0) : -α + -conj α ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.zero_re] at h'
  exact hα (by linarith)

/-- **PROVED.** A single off-line character has Abel–Cesàro self-form tending to `0`. -/
theorem tendsto_single_offline {α : ℂ} (hα : α.re ≠ 0) (c : ℂ) :
    Tendsto (fun ε : ℝ => abelForm ε (fun _ : Fin 1 => α) (fun _ => c) (fun _ => c))
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_abelForm (fun _ : Fin 1 => α) (fun _ => c) (fun _ => c)
  have h0 := conj_add_ne_zero hα
  simpa [Fin.sum_univ_one, h0] using h

/-- **PROVED.** The shadow pair `F = c e^{αu} + d e^{−ᾱu}`, `Re α ≠ 0`, has
`⟨F, F⟩_ε → 4 · Re (c̄ d)` as `ε → 0⁺`. -/
theorem tendsto_hyperbolic {α : ℂ} (hα : α.re ≠ 0) (c d : ℂ) :
    Tendsto (fun ε : ℝ => abelForm ε ![α, -conj α] ![c, d] ![c, d]) (𝓝[>] 0)
      (𝓝 (((4 * (conj c * d).re : ℝ)) : ℂ)) := by
  have h := tendsto_abelForm ![α, -conj α] ![c, d] ![c, d]
  have h0 := conj_add_ne_zero hα
  have h1 := neg_add_neg_ne_zero hα
  have hv : (2 * ∑ i, ∑ j,
      if conj (![α, -conj α] i) + ![α, -conj α] j = 0
        then conj (![c, d] i) * ![c, d] j else 0 : ℂ)
      = (((4 * (conj c * d).re : ℝ)) : ℂ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_neg, Complex.conj_conj]
    have e2 : conj α + -conj α = 0 := by ring
    have e3 : -α + α = 0 := by ring
    simp only [h0, h1, e2, e3, if_false, if_true, zero_add, add_zero]
    have hz : conj c * d + conj d * c = ((2 * (conj c * d).re : ℝ) : ℂ) := by
      have := Complex.add_conj (conj c * d)
      simpa [mul_comm, map_mul, Complex.conj_conj] using this
    push_cast at hz ⊢
    linear_combination 2 * hz
  rwa [hv] at h

/-- **PROVED.** The Abel–Cesàro limit on a shadow pair is indefinite, of signature
`(1, 1)`: it tends to `4` at `(c, d) = (1, 1)` and to `−4` at `(1, −1)`. -/
theorem hyperbolic_pair_indefinite {α : ℂ} (hα : α.re ≠ 0) :
    Tendsto (fun ε : ℝ => abelForm ε ![α, -conj α] ![1, 1] ![1, 1]) (𝓝[>] 0) (𝓝 4) ∧
    Tendsto (fun ε : ℝ => abelForm ε ![α, -conj α] ![1, -1] ![1, -1]) (𝓝[>] 0) (𝓝 (-4)) := by
  refine ⟨?_, ?_⟩
  · have h := tendsto_hyperbolic hα 1 1
    simpa using h
  · have h := tendsto_hyperbolic hα 1 (-1)
    simpa using h

end GppCesaroHyperbolic

#print axioms GppCesaroHyperbolic.tendsto_single_offline
#print axioms GppCesaroHyperbolic.tendsto_hyperbolic
#print axioms GppCesaroHyperbolic.hyperbolic_pair_indefinite
