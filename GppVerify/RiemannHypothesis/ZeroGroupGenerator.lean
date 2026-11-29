/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance: Claude Code)
-/
import GppVerify.RiemannHypothesis.WeilZeroEmbedding
import GppVerify.Upstream.StoneTheorem

/-!
# The Stone generator of the zero-space dilation group

Under `OnLine` (every nontrivial zero of `ζ` on `Re = 1/2`), `ZeroHilbertSpace` builds the complex
Hilbert space `H = ℓ²(zeros)` with the unitary dilation group `evolve t` (multiplication of the
`ρ`-th coordinate by `e^{(ρ − 1/2) t} = e^{i γ_ρ t}`, `γ_ρ = Im ρ`) and `WeilZeroEmbedding` proves
that it is strongly continuous. This file applies `Upstream/StoneTheorem` to it:

* `eg hL`: the group as a `StronglyContinuousUnitaryGroup H`;
* `mem_domain_iff`: a vector `x` is in the domain of the generator iff `(γ_ρ x_ρ)_ρ ∈ ℓ²`;
* `generator_coord`: on the domain, `(A x)_ρ = γ_ρ x_ρ`: the generator is multiplication by the
  ordinates of the zeros;
* `isSelfAdjoint_generator`: `A` is self-adjoint (Stone's theorem, upstream);
* `generator_single`: each ordinate `γ_ρ` is an eigenvalue, with eigenvector the basis vector at `ρ`.

**Hypothesis.** `OnLine` is a hypothesis of every statement: the unitary group exists only because
the line holds (`‖e^{(ρ−1/2)t}‖ = 1` needs `Re ρ = 1/2`), so this is the spectral side of the
theory and does not explain the line. **Complex space.** The arithmetic Hilbert space of
`WeilFormHilbert` is a real Hilbert space; the generator lives on `ℓ²(zeros)`, its complexification
(`arithmetic_space_is_real_form`). The conjugation `ρ ↦ ρ̄` sends `γ` to `−γ`, so `A` anticommutes
with it and does not preserve the real form.
-/

open Complex Filter Topology GppZeroHilbert
open scoped ENNReal

noncomputable section

namespace GppZeroGenerator

/-- The ordinate `γ_ρ = Im ρ` of a nontrivial zero. -/
def gam (ρ : Zero) : ℝ := (ρ : ℂ).im

theorem sub_half_eq (hL : OnLine) (ρ : Zero) : (ρ : ℂ) - 1 / 2 = Complex.I * (gam ρ : ℂ) := by
  have hre : (ρ : ℂ).re = 1 / 2 := hL ρ ρ.2
  apply Complex.ext <;> simp [gam, hre]

/-- The phase is differentiable at `0` with derivative `ρ − 1/2` (no hypothesis needed). -/
theorem hasDerivAt_phase (ρ : Zero) :
    HasDerivAt (fun t : ℝ => phase t ρ) ((ρ : ℂ) - 1 / 2) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul ((ρ : ℂ) - 1 / 2)).cexp
  simpa [phase] using h

theorem norm_phase_sub_one_le (hL : OnLine) (t : ℝ) (ρ : Zero) :
    ‖phase t ρ - 1‖ ≤ |gam ρ| * |t| := by
  have h1 : ((ρ : ℂ) - 1 / 2) * (t : ℂ) = Complex.I * ((gam ρ * t : ℝ) : ℂ) := by
    rw [sub_half_eq hL]
    push_cast
    ring_nf
  have hp : phase t ρ = Complex.exp (Complex.I * ((gam ρ * t : ℝ) : ℂ)) := by
    unfold phase
    rw [h1]
  rw [hp]
  calc _ ≤ ‖(gam ρ * t : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |gam ρ| * |t| := by rw [Real.norm_eq_abs, abs_mul]

/-- **The dilation group of the zero space is a strongly continuous unitary group.** -/
def eg (hL : OnLine) : StronglyContinuousUnitaryGroup H where
  toFun t := (evolve hL t).toLinearIsometry
  map_zero' x := evolve_zero hL x
  map_add' s t x := evolve_add hL s t x
  continuous' x := by
    refine continuous_iff_continuousAt.2 fun t0 => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have key : ∀ t : ℝ, ‖evolve hL t x - evolve hL t0 x‖ = ‖evolve hL (t - t0) x - x‖ := by
      intro t
      have h : evolve hL t x = evolve hL t0 (evolve hL (t - t0) x) := by
        rw [← evolve_add]; congr 1; ring_nf
      show ‖evolve hL t x - evolve hL t0 x‖ = _
      rw [h, ← map_sub, (evolve hL t0).norm_map]
    have h0 : Tendsto (fun t : ℝ => t - t0) (𝓝 t0) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simp_rw [show ∀ t : ℝ, (fun t => ‖(evolve hL t).toLinearIsometry x - (evolve hL t0).toLinearIsometry x‖) t
      = ‖evolve hL (t - t0) x - x‖ from fun t => key t]
    exact (GppWeilZero.evolve_tendsto hL x).comp h0

@[simp] theorem eg_apply (hL : OnLine) (t : ℝ) (x : H) : eg hL t x = evolve hL t x := rfl

section domain

theorem memℓp_two_of_norm_le {f g : Zero → ℂ} (hf : Memℓp f 2) (h : ∀ ρ, ‖g ρ‖ ≤ ‖f ρ‖) :
    Memℓp g 2 := by
  have hf' := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).1 hf
  refine (memℓp_gen_iff (by simp)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf' ⊢
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun ρ => pow_le_pow_left₀ (norm_nonneg _) (h ρ) 2) hf'

theorem norm_sub_half (hL : OnLine) (ρ : Zero) : ‖(ρ : ℂ) - 1 / 2‖ = |gam ρ| := by
  rw [sub_half_eq hL, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- If the orbit of `x` has derivative `y` at `0`, then `y ρ = (ρ − 1/2) x ρ` for every zero. -/
theorem deriv_coord (hL : OnLine) {x y : H}
    (hy : HasDerivAt (fun t : ℝ => evolve hL t x) y 0) (ρ : Zero) :
    y ρ = ((ρ : ℂ) - 1 / 2) * x ρ := by
  have hl := ((lp.evalCLM ℂ (fun _ : Zero => ℂ) 2 ρ).restrictScalars ℝ).hasFDerivAt
    (x := evolve hL 0 x)
  have hc := hl.comp_hasDerivAt (f := fun t : ℝ => evolve hL t x) (0 : ℝ) hy
  have hs : HasDerivAt (fun t : ℝ => phase t ρ * x ρ) (((ρ : ℂ) - 1 / 2) * x ρ) 0 := by
    simpa using (hasDerivAt_phase ρ).mul_const (x ρ)
  have hc' : HasDerivAt (fun t : ℝ => phase t ρ * x ρ) (y ρ) 0 := hc
  exact hc'.unique hs

theorem memℓp_deriv_vec (hL : OnLine) (x : H)
    (hx : Memℓp (fun ρ : Zero => (gam ρ : ℂ) * x ρ) 2) :
    Memℓp (fun ρ : Zero => ((ρ : ℂ) - 1 / 2) * x ρ) 2 := by
  refine memℓp_two_of_norm_le hx fun ρ => ?_
  rw [norm_mul, norm_mul, norm_sub_half hL, Complex.norm_real, Real.norm_eq_abs]

/-- The candidate derivative `i γ x` of the orbit at `0`. -/
def derivVec (hL : OnLine) (x : H) (hx : Memℓp (fun ρ : Zero => (gam ρ : ℂ) * x ρ) 2) : H :=
  ⟨fun ρ => ((ρ : ℂ) - 1 / 2) * x ρ, memℓp_deriv_vec hL x hx⟩

/-- **The orbit is differentiable at `0` on `{x : (γ_ρ x_ρ) ∈ ℓ²}`**, with derivative `i γ x`
(dominated convergence on the coordinates; the bound is `|e^{iγt} − 1| ≤ |γ t|`). -/
theorem hasDerivAt_evolve (hL : OnLine) (x : H)
    (hx : Memℓp (fun ρ : Zero => (gam ρ : ℂ) * x ρ) 2) :
    HasDerivAt (fun t : ℝ => evolve hL t x) (derivVec hL x hx) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsum : Summable (fun ρ : Zero => ‖(gam ρ : ℂ) * x ρ‖ ^ 2) := by
    have := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by simp)).1 hx
    simpa [Real.rpow_two] using this
  have hsq : ∀ t : ℝ, ‖t⁻¹ • (evolve hL (0 + t) x - evolve hL 0 x) - derivVec hL x hx‖ ^ 2 =
      ∑' ρ : Zero, ‖t⁻¹ • (phase t ρ - 1) - ((ρ : ℂ) - 1 / 2)‖ ^ 2 * ‖x ρ‖ ^ 2 := by
    intro t
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp)
      (t⁻¹ • (evolve hL (0 + t) x - evolve hL 0 x) - derivVec hL x hx)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]
    refine tsum_congr fun ρ => ?_
    have hc : (t⁻¹ • (evolve hL (0 + t) x - evolve hL 0 x) - derivVec hL x hx) ρ =
        (t⁻¹ • (phase t ρ - 1) - ((ρ : ℂ) - 1 / 2)) * x ρ := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply,
        zero_add, evolve_apply, evolve_apply, phase_zero, Complex.real_smul, Complex.real_smul]
      show _ = _
      simp only [derivVec]
      ring
    rw [hc, norm_mul, mul_pow]
  have hlim : Tendsto (fun t : ℝ => ∑' ρ : Zero,
      ‖t⁻¹ • (phase t ρ - 1) - ((ρ : ℂ) - 1 / 2)‖ ^ 2 * ‖x ρ‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≠] (0 : ℝ))
      (f := fun (t : ℝ) (ρ : Zero) => ‖t⁻¹ • (phase t ρ - 1) - ((ρ : ℂ) - 1 / 2)‖ ^ 2 * ‖x ρ‖ ^ 2)
      (g := fun _ => (0 : ℝ)) (bound := fun ρ => 4 * ‖(gam ρ : ℂ) * x ρ‖ ^ 2) (hsum.mul_left 4)
      (fun ρ => by
        have h0 := (hasDerivAt_phase ρ).tendsto_slope_zero
        simp only [zero_add, phase_zero] at h0
        have := ((h0.sub_const ((ρ : ℂ) - 1 / 2)).norm.pow 2).mul_const (‖x ρ‖ ^ 2)
        simpa using this)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht ρ
        have ht0 : t ≠ 0 := ht
        have h1 : ‖t⁻¹ • (phase t ρ - 1)‖ ≤ |gam ρ| := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs]
          have := norm_phase_sub_one_le hL t ρ
          have hpos : 0 < |t| := abs_pos.2 ht0
          calc |t|⁻¹ * ‖phase t ρ - 1‖ ≤ |t|⁻¹ * (|gam ρ| * |t|) :=
                mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
            _ = |gam ρ| := by field_simp
        have h2 : ‖t⁻¹ • (phase t ρ - 1) - ((ρ : ℂ) - 1 / 2)‖ ≤ 2 * |gam ρ| := by
          calc _ ≤ ‖t⁻¹ • (phase t ρ - 1)‖ + ‖(ρ : ℂ) - 1 / 2‖ := norm_sub_le _ _
            _ ≤ |gam ρ| + |gam ρ| := by rw [norm_sub_half hL]; linarith [h1]
            _ = 2 * |gam ρ| := by ring
        rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ (2 * |gam ρ|) ^ 2 * ‖x ρ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _)
          _ = 4 * (|gam ρ| * ‖x ρ‖) ^ 2 := by ring)
    simpa using this
  have h3 : Tendsto (fun t : ℝ => Real.sqrt
      (‖t⁻¹ • (evolve hL (0 + t) x - evolve hL 0 x) - derivVec hL x hx‖ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    simp_rw [hsq]
    simpa using hlim.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h3

/-- **The domain of the generator**: `x` is in it iff `(γ_ρ x_ρ)_ρ ∈ ℓ²`. -/
theorem mem_domain_iff (hL : OnLine) (x : H) :
    x ∈ (eg hL).domain ↔ Memℓp (fun ρ : Zero => (gam ρ : ℂ) * x ρ) 2 := by
  rw [StronglyContinuousUnitaryGroup.mem_domain]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : HasDerivAt (fun t : ℝ => evolve hL t x) y 0 := hy
    refine memℓp_two_of_norm_le y.2 fun ρ => ?_
    rw [deriv_coord hL hy' ρ, norm_mul, norm_mul, norm_sub_half hL, Complex.norm_real,
      Real.norm_eq_abs]
  · intro hx
    exact ⟨derivVec hL x hx, hasDerivAt_evolve hL x hx⟩

/-- **The generator is multiplication by the ordinates**: `(A x)_ρ = γ_ρ x_ρ` on its domain. -/
theorem generator_coord (hL : OnLine) (x : (eg hL).domain) (ρ : Zero) :
    (eg hL).generator x ρ = (gam ρ : ℂ) * (x : H) ρ := by
  have hx := (mem_domain_iff hL x).1 x.2
  have hd : (eg hL).dU (x : H) = derivVec hL x hx :=
    (hasDerivAt_evolve hL x hx).deriv
  rw [StronglyContinuousUnitaryGroup.generator_apply, hd]
  simp only [derivVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [sub_half_eq hL]
  ring_nf
  simp

/-- **Stone's theorem for the zero space**: the generator is self-adjoint. -/
theorem isSelfAdjoint_generator (hL : OnLine) : IsSelfAdjoint (eg hL).generator :=
  (eg hL).isSelfAdjoint_generator

theorem coord_single_mul (ρ ρ' : Zero) :
    (gam ρ' : ℂ) * (lp.single 2 ρ (1 : ℂ) : H) ρ' = ((gam ρ : ℂ) • lp.single 2 ρ (1 : ℂ) : H) ρ' := by
  have hs : ((gam ρ : ℂ) • lp.single 2 ρ (1 : ℂ) : H) ρ' =
      (gam ρ : ℂ) * (lp.single 2 ρ (1 : ℂ) : H) ρ' := by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hs]
  by_cases h : ρ' = ρ
  · subst h; rfl
  · rw [lp.single_apply_ne (E := fun _ : Zero => ℂ) 2 ρ (1 : ℂ) h]; simp

/-- The basis vector at a zero `ρ` lies in the domain of the generator. -/
theorem single_mem_domain (hL : OnLine) (ρ : Zero) :
    (lp.single 2 ρ (1 : ℂ) : H) ∈ (eg hL).domain := by
  rw [mem_domain_iff]
  have : (fun ρ' : Zero => (gam ρ' : ℂ) * (lp.single 2 ρ (1 : ℂ) : H) ρ') =
      ⇑((gam ρ : ℂ) • lp.single 2 ρ (1 : ℂ) : H) := funext (coord_single_mul ρ)
  rw [this]
  exact lp.memℓp _

/-- **Every ordinate is an eigenvalue of the self-adjoint generator**, with the basis vector at
`ρ` as eigenvector: `A e_ρ = γ_ρ e_ρ`. -/
theorem generator_single (hL : OnLine) (ρ : Zero) :
    (eg hL).generator ⟨lp.single 2 ρ (1 : ℂ), single_mem_domain hL ρ⟩ =
      (gam ρ : ℂ) • lp.single 2 ρ (1 : ℂ) := by
  refine lp.ext (funext fun ρ' => ?_)
  exact (generator_coord hL ⟨_, single_mem_domain hL ρ⟩ ρ').trans (coord_single_mul ρ ρ')

end domain

end GppZeroGenerator

#print axioms GppZeroGenerator.norm_phase_sub_one_le
#print axioms GppZeroGenerator.eg
#print axioms GppZeroGenerator.hasDerivAt_evolve
#print axioms GppZeroGenerator.mem_domain_iff
#print axioms GppZeroGenerator.generator_coord
#print axioms GppZeroGenerator.isSelfAdjoint_generator
#print axioms GppZeroGenerator.generator_single
