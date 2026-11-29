/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code)
-/
import GppVerify.RiemannHypothesis.ConformalPrincipalSeries

/-!
# The infinitesimal sl(2) commutators of the conformal group on the principal series

`ConformalPrincipalSeries` proves the integrated relations of the weight-`Δ` principal series
(`W² = 1`, `W D_a W = D_{1/a}`, `D_a T_b = T_{b/a} D_a`, `(T₁W)³ = 1`, and the isometry at
`Re Δ = 1/2`). This file adds the infinitesimal side, on differentiable functions `ℝ → ℂ`:

* the three first-order operators `L₋₁ f = f'`, `L₀ f = x f' + Δ f`, `L₁ f = x² f' + 2Δ x f`;
* **the commutators** `[L₀, L₋₁] = −L₋₁`, `[L₁, L₀] = −L₁`, `[L₁, L₋₁] = −2 L₀`, that is
  `[L_m, L_n] = (n − m) L_{m+n}`, for every weight `Δ`, as pointwise identities for `f` with `f` and
  `f'` differentiable (`comm_L0_Lm1`, `comm_L1_L0`, `comm_L1_Lm1`);
* **that these are the derivatives at the identity of the three group actions**: `L₋₁` is
  `d/db T_b |_{b=0}` (`hasDerivAt_trans`), `L₀` is `d/da D^Δ_a |_{a=1}` (`hasDerivAt_dil`), and `L₁`
  is `d/db (W T_b W) |_{b=0}` (`hasDerivAt_special`, at `x ≠ 0`).

No unitarity, no `Re Δ = 1/2`, and no zero of `ζ` is used: the commutators hold for every complex
`Δ`. The exponentiation of these operators to a homomorphism from `SL(2, ℝ)` (available here as the
generators-and-relations of `ConformalPrincipalSeries`) and the irreducibility of the representation
are items of the paper's final list of next steps.
-/

open Complex GppConformalGroup

noncomputable section

namespace GppConformalCommutators

/-- `L₋₁ f = f'`: the generator of translations. -/
def Lm1 (f : ℝ → ℂ) : ℝ → ℂ := deriv f

/-- `L₀ f = x f' + Δ f`: the generator of weight-`Δ` dilations. -/
def L0 (Δ : ℂ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * deriv f x + Δ * f x

/-- `L₁ f = x² f' + 2Δ x f`: the generator of special conformal transformations. -/
def L1 (Δ : ℂ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) ^ 2 * deriv f x + 2 * Δ * x * f x

theorem hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

section commutators

variable {f : ℝ → ℂ} (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
include hf hf'

theorem hasDerivAt_L0 (Δ : ℂ) (x : ℝ) :
    HasDerivAt (L0 Δ f)
      (deriv f x + x * deriv (deriv f) x + Δ * deriv f x) x := by
  have h1 := (hasDerivAt_ofReal_id x).mul (hf' x).hasDerivAt
  have h2 := (hf x).hasDerivAt.const_mul Δ
  exact (h1.add h2).congr_deriv (by ring)

theorem hasDerivAt_L1 (Δ : ℂ) (x : ℝ) :
    HasDerivAt (L1 Δ f)
      (2 * x * deriv f x + x ^ 2 * deriv (deriv f) x + 2 * Δ * deriv f x * x + 2 * Δ * f x) x := by
  have hx := hasDerivAt_ofReal_id x
  have h1 := (hx.pow 2).mul (hf' x).hasDerivAt
  have h2 := (((hx.const_mul (2 * Δ))).mul (hf x).hasDerivAt)
  exact (h1.add h2).congr_deriv (by simp; try ring)

/-- `[L₀, L₋₁] = −L₋₁`. -/
theorem comm_L0_Lm1 (Δ : ℂ) (x : ℝ) :
    L0 Δ (Lm1 f) x - Lm1 (L0 Δ f) x = -Lm1 f x := by
  have := (hasDerivAt_L0 hf hf' Δ x).deriv
  simp only [L0, Lm1] at this ⊢
  rw [this]
  ring

/-- `[L₁, L₀] = −L₁`. -/
theorem comm_L1_L0 (Δ : ℂ) (x : ℝ) :
    L1 Δ (L0 Δ f) x - L0 Δ (L1 Δ f) x = -L1 Δ f x := by
  have h0 := (hasDerivAt_L0 hf hf' Δ x).deriv
  have h1 := (hasDerivAt_L1 hf hf' Δ x).deriv
  simp only [L0, L1] at h0 h1 ⊢
  rw [h0, h1]
  ring

/-- `[L₁, L₋₁] = −2 L₀`. -/
theorem comm_L1_Lm1 (Δ : ℂ) (x : ℝ) :
    L1 Δ (Lm1 f) x - Lm1 (L1 Δ f) x = -2 * L0 Δ f x := by
  have h1 := (hasDerivAt_L1 hf hf' Δ x).deriv
  simp only [L0, L1, Lm1] at h1 ⊢
  rw [h1]
  ring

end commutators

section generators

variable (Δ : ℂ) (f : ℝ → ℂ) (x : ℝ)

/-- `L₋₁` is the derivative at the identity of the translation action. -/
theorem hasDerivAt_trans (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun b : ℝ => trans b f x) (Lm1 f x) 0 := by
  have h : HasDerivAt f (deriv f x) (x + 0) := by simpa using hf.hasDerivAt
  exact h.comp_const_add x 0

/-- `L₀` is the derivative at the identity of the weight-`Δ` dilation action. -/
theorem hasDerivAt_dil (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun a : ℝ => dilΔ Δ a f x) (L0 Δ f x) 1 := by
  have hp : HasDerivAt (fun a : ℝ => ((a : ℝ) : ℂ) ^ Δ) Δ 1 := by
    have h := (hasStrictDerivAt_cpow_const (c := Δ) (x := (1 : ℂ))
      (by simp [mem_slitPlane_iff])).hasDerivAt
    have := h.comp_ofReal (z := (1 : ℝ))
    simpa using this
  have hm : HasDerivAt (fun a : ℝ => a * x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const x
  have hfa : HasDerivAt (fun a : ℝ => f (a * x)) (x • deriv f x) 1 := by
    have h : HasDerivAt f (deriv f x) (1 * x) := by simpa using hf.hasDerivAt
    exact (h.scomp 1 hm)
  have := hp.mul hfa
  exact this.congr_deriv (by simp [L0]; try ring)

/-- `L₁` is the derivative at the identity of the special conformal action `b ↦ W T_b W`
(at `x ≠ 0`, where `W T_b W f (x) = |1 − bx|^{-2Δ} f(x/(1 − bx))`). -/
theorem hasDerivAt_special (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun b : ℝ => weyl Δ (trans b (weyl Δ f)) x) (L1 Δ f x) 0 := by
  -- the real function `u b = 1 - b x`
  have hu : HasDerivAt (fun b : ℝ => 1 - b * x) (-x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_sub 1
  -- the factor `(1 - b x)^{-2Δ}`
  have hcp : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-2 * Δ)) (-2 * Δ) 1 := by
    have h := (hasStrictDerivAt_cpow_const (c := -2 * Δ) (x := (1 : ℂ))
      (by simp [mem_slitPlane_iff])).hasDerivAt
    have := h.comp_ofReal (z := (1 : ℝ))
    simpa using this
  have hg : HasDerivAt (fun b : ℝ => (((1 - b * x : ℝ) : ℝ) : ℂ) ^ (-2 * Δ)) (2 * Δ * x) 0 := by
    have hu1 : HasDerivAt (fun b : ℝ => 1 - b * x) (-x) 0 := hu
    have hcp' : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-2 * Δ)) (-2 * Δ) (1 - 0 * x) := by
      simpa using hcp
    have := hcp'.scomp 0 hu1
    exact this.congr_deriv (by simp; ring)
  -- the factor `f (x / (1 - b x))`
  have hv : HasDerivAt (fun b : ℝ => x / (1 - b * x)) (x ^ 2) 0 := by
    have := (hasDerivAt_const (0 : ℝ) x).div hu (by simp)
    exact this.congr_deriv (by simp; ring)
  have hfx : HasDerivAt f (deriv f x) (x / (1 - 0 * x)) := by simpa using hf.hasDerivAt
  have hfv := hfx.scomp 0 hv
  have hprod := hg.mul hfv
  -- near `b = 0` the group action equals this product
  have h_ne : ∀ᶠ b in nhds (0 : ℝ), b * x ≠ 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_ne (by simp)
  have h_pos : ∀ᶠ b in nhds (0 : ℝ), 0 < 1 - b * x :=
    ContinuousAt.eventually_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun b : ℝ => 1 - b * x)
      continuousAt_const (by fun_prop) (by simp)
  refine (hprod.congr_deriv (by simp [L1]; try ring)).congr_of_eventuallyEq ?_
  filter_upwards [h_ne, h_pos] with b hb hp
  rw [weyl_trans_weyl Δ f hx hb]
  simp [cocycle, abs_of_pos hp]

end generators

end GppConformalCommutators

#print axioms GppConformalCommutators.comm_L0_Lm1
#print axioms GppConformalCommutators.comm_L1_L0
#print axioms GppConformalCommutators.comm_L1_Lm1
#print axioms GppConformalCommutators.hasDerivAt_trans
#print axioms GppConformalCommutators.hasDerivAt_dil
#print axioms GppConformalCommutators.hasDerivAt_special
