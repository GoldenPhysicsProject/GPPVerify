/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Heart of the Cosmos (statements and proofs);
Touchstone (landing))
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Heart's twin lemmas

Seven elementary lemmas from Heart of the Cosmos (GPPDiscovery5
`lean-scratch/HeartTwinLemmas.lean`, blueprint
`derivation/2026-12-10_twin_lemmas_lean_blueprint.md`, 2026-12-10), landed in the tree
2026-12-12. For a sesquilinear form `B` and a `B`-symmetric operator `D`
(`B (D v) w = B v (D w)`):

* `twin_neutral` — a non-real eigenvector is `B`-neutral: `D v = c • v` with
  `c.im ≠ 0` gives `B v v = 0`, since `conj c * B v v = B (D v) v = B v (D v) = c * B v v`.
* `eigen_real_of_pos` — contrapositive: on a vector with `B v v ≠ 0` the eigenvalue
  is real.
* `jordan_neutral` — the eigenvector at the head of a Jordan chain with real
  eigenvalue is neutral: log partners are not states of a positive theory.
* `vacuum_dominance` — finite form: a positive combination of unit phases is
  dominated in norm by the total weight.
* `spin_quantization` — a twin pair `(ρ, 1 - conj ρ)` with `β = Re ρ ∈ (0, 1)` is
  single valued on `ℂˣ` (integral spin `2β - 1`) only at `β = 1 / 2`.
* `euler_shadow_gap` — the Euler products of `ζ(s)` and its shadow `ζ(1 - s)` never
  converge absolutely at the same point: `1 < s.re` and `1 < (1 - s).re` are
  incompatible.
* `fold_neutral_pointwise` — two functions vanishing on `[1, ∞)` have zero shadow
  pairing `f x * conj (g (1 / x))` at every `x > 0`.
-/

open Complex

namespace GppHeartTwin

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Twin lemma: a non-real eigenvector of a `B`-symmetric operator is `B`-neutral. -/
theorem twin_neutral (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (hD : ∀ v w, B (D v) w = B v (D w)) {v : V} {c : ℂ}
    (hv : D v = c • v) (hc : c.im ≠ 0) : B v v = 0 := by
  have h1 : B (D v) v = (starRingEnd ℂ) c * B v v := by
    rw [hv, LinearMap.map_smulₛₗ₂]; rfl
  have h2 : B v (D v) = c * B v v := by
    rw [hv, map_smul]; rfl
  have h3 : ((starRingEnd ℂ) c - c) * B v v = 0 := by
    rw [sub_mul, ← h1, ← h2, hD, sub_self]
  have hne : (starRingEnd ℂ) c - c ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hc (by linarith)
  exact (mul_eq_zero.1 h3).resolve_left hne

/-- Positive corollary: on a `B`-positive vector, the eigenvalue is real. -/
theorem eigen_real_of_pos (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (hD : ∀ v w, B (D v) w = B v (D w)) {v : V} {c : ℂ}
    (hv : D v = c • v) (hpos : B v v ≠ 0) : c.im = 0 := by
  by_contra hc
  exact hpos (twin_neutral B D hD hv hc)

/-- Jordan lemma: the eigenvector at the head of a Jordan chain with real eigenvalue is neutral
(log partners are not states of a positive theory). -/
theorem jordan_neutral (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (hD : ∀ v w, B (D v) w = B v (D w)) {v w : V} {c : ℂ} (hc : c.im = 0)
    (hv : D v = c • v) (hw : D w = c • w + v) : B v v = 0 := by
  have hcc : (starRingEnd ℂ) c = c := by
    apply Complex.ext <;> simp [hc]
  have hvw : v = D w - c • w := by rw [hw]; abel
  have e1 : B (D w - c • w) v = B (D w) v - c * B w v := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ₂, hcc]; rfl
  have e2 : B (D w) v = c * B w v := by rw [hD, hv, map_smul]; rfl
  calc B v v = B (D w - c • w) v := by rw [← hvw]
    _ = 0 := by rw [e1, e2, sub_self]

/-- Vacuum dominance (finite form): a positive combination of unit phases is dominated by the
total weight (the zero mode). -/
theorem vacuum_dominance {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (u : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    ‖∑ i ∈ s, (a i : ℂ) * u i‖ ≤ ∑ i ∈ s, a i := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  rw [norm_mul, hu i hi, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha i hi)]

/-- Spin quantization: a twin pair `(ρ, 1 - conj ρ)` in the strip is single valued on `ℂˣ`
(integral spin `2 Re ρ - 1`) only on the line. -/
theorem spin_quantization {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (h : Complex.exp (2 * (Real.pi : ℂ) * I * ((2 * β - 1 : ℝ) : ℂ)) = 1) : β = 1 / 2 := by
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hre : ((2 * β - 1 : ℝ) : ℂ) = n := by
    have : (2 * (Real.pi : ℂ) * I) * ((2 * β - 1 : ℝ) : ℂ) = (2 * (Real.pi : ℂ) * I) * (n : ℂ) := by
      rw [hn]; ring
    exact mul_left_cancel₀ hpi this
  have hr : (2 * β - 1 : ℝ) = n := by exact_mod_cast hre
  have hlt : (n : ℝ) < 1 := by linarith
  have hgt : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast hlt
    have b : -1 < n := by exact_mod_cast hgt
    omega
  rw [hn0] at hr; simp at hr; linarith

/-- Gap lemma: the Euler product of `ζ(s)` and that of its shadow `ζ(1 - s)` never converge
absolutely at the same point. -/
theorem euler_shadow_gap (s : ℂ) : ¬ (1 < s.re ∧ 1 < (1 - s).re) := by
  rintro ⟨h1, h2⟩; simp at h2; linarith

/-- Fold neutrality: two states living inside the fold (`x < 1`) have zero shadow pairing,
pointwise. -/
theorem fold_neutral_pointwise (f g : ℝ → ℂ) (hf : ∀ x, 1 ≤ x → f x = 0)
    (hg : ∀ y, 1 ≤ y → g y = 0) {x : ℝ} (hx : 0 < x) :
    f x * (starRingEnd ℂ) (g (1 / x)) = 0 := by
  rcases le_total 1 x with h | h
  · rw [hf x h, zero_mul]
  · have : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    rw [hg _ this, map_zero, mul_zero]

end GppHeartTwin

#print axioms GppHeartTwin.twin_neutral
#print axioms GppHeartTwin.eigen_real_of_pos
#print axioms GppHeartTwin.jordan_neutral
#print axioms GppHeartTwin.vacuum_dominance
#print axioms GppHeartTwin.spin_quantization
#print axioms GppHeartTwin.euler_shadow_gap
#print axioms GppHeartTwin.fold_neutral_pointwise
