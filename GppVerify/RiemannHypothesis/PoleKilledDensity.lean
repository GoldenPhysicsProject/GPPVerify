import GppVerify.RiemannHypothesis.GwefFactorisation
import GppVerify.RiemannHypothesis.PacketPairingWeilForm

/-!
# Positivity on the pole-killed class forces the line

`GppGwefAssembly.online_of_pairing_nonneg` takes nonnegativity of
`Σ_ρ m(ρ) Ψf(ρ) Ψf(1 − ρ)` for every test function `f`. This file proves the same conclusion
from nonnegativity on the pole-killed class `GppPacketPairing.PoleKilled`
(`Ψf(0) = Ψf(1) = 0`) alone, with no additional hypothesis.

Source: Turbo's density argument (GPP-bridge Week 31, audit of ring 8210287671, point 4);
the Lean route below replaces the two bump families by translates of one fixed bump.

## Proof

* `bump`, `tb`: one fixed smooth bump and its translates `u ↦ bump (u − t)`; the transform of a
  translate is `exp((s − ½) t) · Ψ bump (s)` (`spectralTransform_tb`).
* `hp N`, `hm N`: the translates at `+N` and `−N`, scaled so that `Ψ(hp N)(1) = 1` and
  `Ψ(hm N)(0) = 1`; the cross pole values are exactly `e^{-N} cc 0 / cc 1` and
  `e^{-N} cc 1 / cc 0` (`hp_zero`, `hm_one`), where `cc x = Ψ bump (x) > 0`.
* `corr f a b N = f − α hp − β hm` with `α, β` the exact solution of the `2 × 2` pole system
  (`corr_poleKilled`: the result is pole-killed).
* `norm_tendsto_zero`: in the weighted `ℓ²` norm of the strip data the two bumps tend to `0`,
  coordinatewise `‖(S (hp N)) ρ‖ = e^{−(1 − Re ρ) N} / cc 1 · ‖(S bump) ρ‖` (and the analogue
  for `hm`), dominated by the fixed summable `‖(S bump) ρ‖² / c²`
  (`norm_hp`, `norm_hm`, `norm_hp_tendsto`, `norm_hm_tendsto`).
* `norm_corr_sub_tendsto`: `S (corr f a b N) → S f` in `ℓ²`.
* `re_nonneg_of_poleKilled`: nonnegativity of the real part of the quadratic form
  `quadraticForm_spectralMap` passes to the limit (`quadraticForm_continuous`).
* `online_of_pairing_nonneg_poleKilled`: apply `online_of_pairing_nonneg` to the extended
  positivity.

Hypotheses are exactly those of `online_of_pairing_nonneg` (`hloc`, `hmpos`, `hcount`, `hstrip`,
`hι`, `hconj`); `hpos` is weakened to the pole-killed class. No `sorry`, no new axiom.
-/

open Complex MeasureTheory Filter
open GppMeyerSpectralWeil GppWeilCriterion GppArithmeticReflection GppGwefInterp GppPacketPairing
open scoped ContDiff

noncomputable section

namespace GppPoleKilledDensity

/-- The fixed real bump: Mathlib's default `ContDiffBump` at `0`. -/
def bump (u : ℝ) : ℝ := (default : ContDiffBump (0 : ℝ)) u

theorem bump_isTest : IsTestFunction bump :=
  ⟨(default : ContDiffBump (0 : ℝ)).contDiff, (default : ContDiffBump (0 : ℝ)).hasCompactSupport⟩

theorem bump_nonneg (u : ℝ) : 0 ≤ bump u := (default : ContDiffBump (0 : ℝ)).nonneg

/-- The transform of the bump at a real point is a positive real number. -/
theorem spectralTransform_bump_real_pos (x : ℝ) : 0 < (spectralTransform bump (x : ℂ)).re ∧
    (spectralTransform bump (x : ℂ)).im = 0 := by
  have hre : spectralTransform bump (x : ℂ) = ((∫ u : ℝ, bump u * Real.exp ((x - 1 / 2) * u) : ℝ) : ℂ) := by
    unfold spectralTransform
    have h := integral_complex_ofReal (μ := volume)
      (f := fun u : ℝ => bump u * Real.exp ((x - 1 / 2) * u))
    rw [← h]
    congr 1
    funext u
    push_cast
    rfl
  rw [hre, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hc : Continuous (fun u : ℝ => bump u * Real.exp ((x - 1 / 2) * u)) :=
    (bump_isTest.1.continuous).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hsupp : HasCompactSupport (fun u : ℝ => bump u * Real.exp ((x - 1 / 2) * u)) :=
    bump_isTest.2.mul_right
  have hint : Integrable (fun u : ℝ => bump u * Real.exp ((x - 1 / 2) * u)) :=
    hc.integrable_of_hasCompactSupport hsupp
  rw [integral_pos_iff_support_of_nonneg (fun u => mul_nonneg (bump_nonneg u) (Real.exp_pos _).le) hint]
  have hsub : Function.support (fun u : ℝ => bump u * Real.exp ((x - 1 / 2) * u)) =
      Metric.ball (0 : ℝ) (default : ContDiffBump (0 : ℝ)).rOut := by
    ext u
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Real.exp_ne_zero, or_false]
    change ¬ (default : ContDiffBump (0 : ℝ)) u = 0 ↔ _
    rw [← ne_eq, ← Function.mem_support, (default : ContDiffBump (0 : ℝ)).support_eq]
  rw [hsub]
  exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (default : ContDiffBump (0 : ℝ)).rOut_pos⟩

/-- A real test function has real transform at real points. -/
theorem spectralTransform_real (f : ℝ → ℝ) (x : ℝ) :
    ∃ r : ℝ, spectralTransform f (x : ℂ) = (r : ℂ) := by
  refine ⟨∫ u : ℝ, f u * Real.exp ((x - 1 / 2) * u), ?_⟩
  unfold spectralTransform
  rw [← integral_complex_ofReal]
  congr 1
  funext u
  push_cast
  rfl

/-- Translation multiplies the transform by an exponential. -/
theorem spectralTransform_translate (f : testFunctions) (t : ℝ) (s : ℂ) :
    spectralTransform (fun u => f (u - t)) s =
      Complex.exp ((s - 1 / 2) * t) * spectralTransform f s := by
  have h := complexTransform_translate (realTestComplex f) t s
  exact h

/-- The bump transform at a real point, as a real number. -/
def cc (x : ℝ) : ℝ := (spectralTransform bump (x : ℂ)).re

theorem cc_pos (x : ℝ) : 0 < cc x := (spectralTransform_bump_real_pos x).1

theorem spectralTransform_bump_eq (x : ℝ) : spectralTransform bump (x : ℂ) = (cc x : ℂ) :=
  Complex.ext (by simp [cc]) (by simpa [cc] using (spectralTransform_bump_real_pos x).2)

/-- The translated bump `u ↦ bump (u - t)` as a test function. -/
def tb (t : ℝ) : testFunctions :=
  ⟨fun u => bump (u - t),
    bump_isTest.1.comp (contDiff_id.sub contDiff_const),
    bump_isTest.2.comp_homeomorph (Homeomorph.subRight t)⟩

theorem spectralTransform_tb (t : ℝ) (s : ℂ) :
    spectralTransform (tb t) s = Complex.exp ((s - 1 / 2) * t) * spectralTransform bump s :=
  spectralTransform_translate ⟨bump, bump_isTest⟩ t s

theorem coe_smul_testFunctions (a : ℝ) (f : testFunctions) :
    ((a • f : testFunctions) : ℝ → ℝ) = fun u => a * f u := by
  funext u
  simp

/-- The bump near `+N`, normalised to transform `1` at the pole `1`. -/
def hp (N : ℝ) : testFunctions := (Real.exp (-N / 2) / cc 1) • tb N

/-- The bump near `-N`, normalised to transform `1` at the pole `0`. -/
def hm (N : ℝ) : testFunctions := (Real.exp (-N / 2) / cc 0) • tb (-N)

theorem spectralTransform_hp (N : ℝ) (s : ℂ) :
    spectralTransform (hp N) s =
      ((Real.exp (-N / 2) / cc 1 : ℝ) : ℂ) *
        (Complex.exp ((s - 1 / 2) * N) * spectralTransform bump s) := by
  have h := spectralTransform_smul (Real.exp (-N / 2) / cc 1) (tb N) s
  rw [← spectralTransform_tb]
  have hc := coe_smul_testFunctions (Real.exp (-N / 2) / cc 1) (tb N)
  change spectralTransform (((Real.exp (-N / 2) / cc 1) • tb N : testFunctions) : ℝ → ℝ) s = _
  rw [hc, h]

theorem spectralTransform_hm (N : ℝ) (s : ℂ) :
    spectralTransform (hm N) s =
      ((Real.exp (-N / 2) / cc 0 : ℝ) : ℂ) *
        (Complex.exp ((s - 1 / 2) * (-N : ℝ)) * spectralTransform bump s) := by
  have h := spectralTransform_smul (Real.exp (-N / 2) / cc 0) (tb (-N)) s
  rw [← spectralTransform_tb]
  have hc := coe_smul_testFunctions (Real.exp (-N / 2) / cc 0) (tb (-N))
  change spectralTransform (((Real.exp (-N / 2) / cc 0) • tb (-N) : testFunctions) : ℝ → ℝ) s = _
  rw [hc, h]

theorem bump_one : spectralTransform bump 1 = (cc 1 : ℂ) := by
  simpa using spectralTransform_bump_eq 1

theorem bump_zero : spectralTransform bump 0 = (cc 0 : ℂ) := by
  simpa using spectralTransform_bump_eq 0

theorem exp_cancel (N : ℝ) : Real.exp (-N / 2) * Real.exp (N / 2) = 1 := by
  rw [← Real.exp_add]; ring_nf; simp

theorem exp_half_sq (N : ℝ) : Real.exp (-N / 2) * Real.exp (-N / 2) = Real.exp (-N) := by
  rw [← Real.exp_add]; ring_nf

/-- `Ψ(hp N)(1) = 1`. -/
theorem hp_one (N : ℝ) : spectralTransform (hp N) 1 = 1 := by
  rw [spectralTransform_hp, bump_one]
  have e1 : Complex.exp (((1 : ℂ) - 1 / 2) * (N : ℂ)) = ((Real.exp (N / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e1]
  have hpos := (cc_pos 1).ne'
  have : (Real.exp (-N / 2) / cc 1) * (Real.exp (N / 2) * cc 1) = 1 := by
    field_simp; rw [← Real.exp_add]; simp
  exact_mod_cast this

/-- `Ψ(hp N)(0) = e^{-N} cc 0 / cc 1`. -/
theorem hp_zero (N : ℝ) :
    spectralTransform (hp N) 0 = ((Real.exp (-N) * cc 0 / cc 1 : ℝ) : ℂ) := by
  rw [spectralTransform_hp, bump_zero]
  have e1 : Complex.exp (((0 : ℂ) - 1 / 2) * (N : ℂ)) = ((Real.exp (-N / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e1]
  have hpos := (cc_pos 1).ne'
  have : (Real.exp (-N / 2) / cc 1) * (Real.exp (-N / 2) * cc 0) = Real.exp (-N) * cc 0 / cc 1 := by
    rw [← exp_half_sq N]; field_simp
  exact_mod_cast this

/-- `Ψ(hm N)(0) = 1`. -/
theorem hm_zero (N : ℝ) : spectralTransform (hm N) 0 = 1 := by
  rw [spectralTransform_hm, bump_zero]
  have e1 : Complex.exp (((0 : ℂ) - 1 / 2) * ((-N : ℝ) : ℂ)) = ((Real.exp (N / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e1]
  have hpos := (cc_pos 0).ne'
  have : (Real.exp (-N / 2) / cc 0) * (Real.exp (N / 2) * cc 0) = 1 := by
    field_simp; rw [← Real.exp_add]; simp
  exact_mod_cast this

/-- `Ψ(hm N)(1) = e^{-N} cc 1 / cc 0`. -/
theorem hm_one (N : ℝ) :
    spectralTransform (hm N) 1 = ((Real.exp (-N) * cc 1 / cc 0 : ℝ) : ℂ) := by
  rw [spectralTransform_hm, bump_one]
  have e1 : Complex.exp (((1 : ℂ) - 1 / 2) * ((-N : ℝ) : ℂ)) = ((Real.exp (-N / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e1]
  have hpos := (cc_pos 0).ne'
  have : (Real.exp (-N / 2) / cc 0) * (Real.exp (-N / 2) * cc 1) = Real.exp (-N) * cc 1 / cc 0 := by
    rw [← exp_half_sq N]; field_simp
  exact_mod_cast this

open scoped lp Topology

/-- The bump as an element of `testFunctions`. -/
def bumpT : testFunctions := ⟨bump, bump_isTest⟩

/-- **The ℓ² estimate (generic form).** If the weighted spectral vectors of a family `G N`
are, coordinatewise, an exponentially decaying multiple of that of the fixed bump, with a rate
`θ ρ > 0` at every point, then their `ℓ²` norms tend to `0`. Dominated convergence against the
fixed summable majorant `‖v ρ‖² / c²`. -/
theorem norm_tendsto_zero (D : StripData) (G : ℕ → testFunctions) (c : ℝ) (hc : 0 < c)
    (θ : D.Z → ℝ) (hθ : ∀ ρ, 0 < θ ρ)
    (hnorm : ∀ (N : ℕ) (ρ : D.Z), ‖D.spectralLinearMap (G N) ρ‖ =
      Real.exp (-(θ ρ) * N) / c * ‖D.spectralLinearMap bumpT ρ‖) :
    Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (G N)‖) Filter.atTop (𝓝 0) := by
  set v := D.spectralLinearMap bumpT with hv
  have hsumm : Summable (fun ρ : D.Z => ‖v ρ‖ ^ 2 / c ^ 2) := by
    have := (lp.memℓp v).summable (p := 2) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    exact this.div_const _
  have hsq : Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (G N)‖ ^ 2) Filter.atTop (𝓝 0) := by
    have hform : ∀ N : ℕ, ‖D.spectralLinearMap (G N)‖ ^ 2 =
        ∑' ρ : D.Z, ‖D.spectralLinearMap (G N) ρ‖ ^ 2 := by
      intro N
      have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (D.spectralLinearMap (G N))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
    simp_rw [hform]
    have h0 : (∑' _ρ : D.Z, (0 : ℝ)) = 0 := tsum_zero
    rw [← h0]
    refine tendsto_tsum_of_dominated_convergence hsumm ?_ ?_
    · intro ρ
      simp_rw [hnorm]
      have hexp : Filter.Tendsto (fun N : ℕ => Real.exp (-(θ ρ) * N)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith [hθ ρ])
            tendsto_natCast_atTop_atTop)
      have : Filter.Tendsto (fun N : ℕ => (Real.exp (-(θ ρ) * N) / c * ‖v ρ‖) ^ 2)
          Filter.atTop (𝓝 ((0 / c * ‖v ρ‖) ^ 2)) :=
        (((hexp.div_const c).mul_const _).pow 2)
      simpa using this
    · refine Filter.Eventually.of_forall (fun N ρ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm, mul_pow, div_pow]
      have hle : Real.exp (-(θ ρ) * N) ^ 2 ≤ 1 := by
        have : Real.exp (-(θ ρ) * N) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hθ ρ, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
        nlinarith [Real.exp_pos (-(θ ρ) * N)]
      have hnn : 0 ≤ ‖v ρ‖ ^ 2 := sq_nonneg _
      calc Real.exp (-(θ ρ) * N) ^ 2 / c ^ 2 * ‖v ρ‖ ^ 2
          ≤ 1 / c ^ 2 * ‖v ρ‖ ^ 2 := by gcongr
        _ = ‖v ρ‖ ^ 2 / c ^ 2 := by ring
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  exact h.congr (fun N => by simp [Real.sqrt_sq (norm_nonneg _)])

theorem norm_spectralLinearMap (D : StripData) (f : testFunctions) (ρ : D.Z) :
    ‖D.spectralLinearMap f ρ‖ = Real.sqrt (D.m ρ) * ‖spectralTransform f ρ‖ := by
  change ‖(Real.sqrt (D.m ρ) : ℂ) * spectralTransform f ρ‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_hp (D : StripData) (N : ℕ) (ρ : D.Z) :
    ‖D.spectralLinearMap (hp N) ρ‖ =
      Real.exp (-(1 - (ρ : ℂ).re) * N) / cc 1 * ‖D.spectralLinearMap bumpT ρ‖ := by
  rw [norm_spectralLinearMap, norm_spectralLinearMap, spectralTransform_hp, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (cc_pos 1)),
    Complex.norm_exp]
  have hre : (((ρ : ℂ) - 1 / 2) * (N : ℝ)).re = ((ρ : ℂ).re - 1 / 2) * N := by simp
  have hb : spectralTransform (bumpT : ℝ → ℝ) (ρ : ℂ) = spectralTransform bump (ρ : ℂ) := rfl
  rw [hre, hb]
  have : Real.exp (-(N : ℝ) / 2) * Real.exp (((ρ : ℂ).re - 1 / 2) * N) =
      Real.exp (-(1 - (ρ : ℂ).re) * N) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.sqrt (D.m ρ) * (Real.exp (-(N : ℝ) / 2) / cc 1 *
        (Real.exp (((ρ : ℂ).re - 1 / 2) * N) * ‖spectralTransform bump (ρ : ℂ)‖))
      = (Real.exp (-(N : ℝ) / 2) * Real.exp (((ρ : ℂ).re - 1 / 2) * N)) / cc 1 *
          (Real.sqrt (D.m ρ) * ‖spectralTransform bump (ρ : ℂ)‖) := by ring
    _ = _ := by rw [this]

theorem norm_hm (D : StripData) (N : ℕ) (ρ : D.Z) :
    ‖D.spectralLinearMap (hm N) ρ‖ =
      Real.exp (-((ρ : ℂ).re) * N) / cc 0 * ‖D.spectralLinearMap bumpT ρ‖ := by
  rw [norm_spectralLinearMap, norm_spectralLinearMap, spectralTransform_hm, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (cc_pos 0)),
    Complex.norm_exp]
  have hre : (((ρ : ℂ) - 1 / 2) * ((-(N : ℝ) : ℝ) : ℂ)).re = -(((ρ : ℂ).re - 1 / 2) * N) := by simp
  have hb : spectralTransform (bumpT : ℝ → ℝ) (ρ : ℂ) = spectralTransform bump (ρ : ℂ) := rfl
  rw [hre, hb]
  have : Real.exp (-(N : ℝ) / 2) * Real.exp (-(((ρ : ℂ).re - 1 / 2) * N)) =
      Real.exp (-((ρ : ℂ).re) * N) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.sqrt (D.m ρ) * (Real.exp (-(N : ℝ) / 2) / cc 0 *
        (Real.exp (-(((ρ : ℂ).re - 1 / 2) * N)) * ‖spectralTransform bump (ρ : ℂ)‖))
      = (Real.exp (-(N : ℝ) / 2) * Real.exp (-(((ρ : ℂ).re - 1 / 2) * N))) / cc 0 *
          (Real.sqrt (D.m ρ) * ‖spectralTransform bump (ρ : ℂ)‖) := by ring
    _ = _ := by rw [this]

theorem norm_hp_tendsto (D : StripData) :
    Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (hp N)‖) Filter.atTop (𝓝 0) :=
  norm_tendsto_zero D (fun N => hp N) (cc 1) (cc_pos 1) (fun ρ => 1 - (ρ : ℂ).re)
    (fun ρ => by linarith [(D.strip ρ ρ.property).2]) (norm_hp D)

theorem norm_hm_tendsto (D : StripData) :
    Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (hm N)‖) Filter.atTop (𝓝 0) :=
  norm_tendsto_zero D (fun N => hm N) (cc 0) (cc_pos 0) (fun ρ => (ρ : ℂ).re)
    (fun ρ => (D.strip ρ ρ.property).1) (norm_hm D)

theorem ST_add (f g : testFunctions) (s : ℂ) :
    spectralTransform ((f + g : testFunctions) : ℝ → ℝ) s =
      spectralTransform f s + spectralTransform g s := spectralTransform_add f g s

theorem ST_smul (a : ℝ) (f : testFunctions) (s : ℂ) :
    spectralTransform ((a • f : testFunctions) : ℝ → ℝ) s = (a : ℂ) * spectralTransform f s :=
  spectralTransform_smul a f s

/-- The pole-killed correction of `f` at scale `N + 1`:
`f - α hp - β hm` with `α, β` solving the `2 × 2` pole system exactly. -/
def corr (f : testFunctions) (a b : ℝ) (N : ℕ) : testFunctions :=
  let M : ℝ := (N : ℝ) + 1
  let η : ℝ := Real.exp (-M) * cc 0 / cc 1
  let ε : ℝ := Real.exp (-M) * cc 1 / cc 0
  let α : ℝ := (a - ε * b) / (1 - ε * η)
  let β : ℝ := (b - η * a) / (1 - ε * η)
  f + (-α) • hp M + (-β) • hm M

theorem exp_neg_succ_tendsto : Filter.Tendsto (fun N : ℕ => Real.exp (-((N : ℝ) + 1))) Filter.atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

theorem corr_poleKilled (f : testFunctions) (a b : ℝ)
    (ha : spectralTransform f 1 = (a : ℂ)) (hb : spectralTransform f 0 = (b : ℂ)) (N : ℕ) :
    PoleKilled ((corr f a b N : testFunctions) : ℝ → ℝ) := by
  have h0 := cc_pos 0
  have h1 := cc_pos 1
  set M : ℝ := (N : ℝ) + 1 with hM
  set η : ℝ := Real.exp (-M) * cc 0 / cc 1 with hη
  set ε : ℝ := Real.exp (-M) * cc 1 / cc 0 with hε
  have hεη : ε * η = Real.exp (-M) ^ 2 := by
    rw [hε, hη]; field_simp
  have hMpos : 0 < M := by positivity
  have hlt : Real.exp (-M) ^ 2 < 1 := by
    have : Real.exp (-M) < 1 := by
      have := Real.exp_lt_exp.2 (show -M < 0 by linarith)
      simpa using this
    nlinarith [Real.exp_pos (-M)]
  have hd : 1 - ε * η ≠ 0 := by rw [hεη]; linarith
  have hr : corr f a b N = f + (-((a - ε * b) / (1 - ε * η))) • hp M +
      (-((b - η * a) / (1 - ε * η))) • hm M := rfl
  simp only [PoleKilled, hr, ST_add, ST_smul, hp_one, hp_zero, hm_zero, hm_one, ha, hb]
  constructor
  · have key : a + (-((a - ε * b) / (1 - ε * η))) * 1 + (-((b - η * a) / (1 - ε * η))) * ε = 0 := by
      field_simp; ring
    exact_mod_cast key
  · have key : b + (-((a - ε * b) / (1 - ε * η))) * η + (-((b - η * a) / (1 - ε * η))) * 1 = 0 := by
      field_simp; ring
    exact_mod_cast key

theorem norm_corr_sub_tendsto (D : StripData) (f : testFunctions) (a b : ℝ) :
    Filter.Tendsto (fun N : ℕ =>
      ‖D.spectralLinearMap (corr f a b N) - D.spectralLinearMap f‖) Filter.atTop (𝓝 0) := by
  have h0 := cc_pos 0
  have h1 := cc_pos 1
  set E : ℕ → ℝ := fun N => Real.exp (-((N : ℝ) + 1)) with hE
  have hEt : Filter.Tendsto E Filter.atTop (𝓝 0) := exp_neg_succ_tendsto
  have hηt : Filter.Tendsto (fun N => E N * cc 0 / cc 1) Filter.atTop (𝓝 0) := by
    simpa using (hEt.mul_const (cc 0)).div_const (cc 1)
  have hεt : Filter.Tendsto (fun N => E N * cc 1 / cc 0) Filter.atTop (𝓝 0) := by
    simpa using (hEt.mul_const (cc 1)).div_const (cc 0)
  have hden : Filter.Tendsto (fun N => 1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1))
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hεt.mul hηt)
  have hαt : Filter.Tendsto (fun N => (a - (E N * cc 1 / cc 0) * b) /
      (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1))) Filter.atTop (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).sub (hεt.mul_const b)
    have h := this.div hden one_ne_zero
    simp only [zero_mul, sub_zero, div_one] at h
    exact h
  have hβt : Filter.Tendsto (fun N => (b - (E N * cc 0 / cc 1) * a) /
      (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1))) Filter.atTop (𝓝 b) := by
    have := (tendsto_const_nhds (x := b)).sub (hηt.mul_const a)
    have h := this.div hden one_ne_zero
    simp only [zero_mul, sub_zero, div_one] at h
    exact h
  have hpt : Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (hp ((N : ℝ) + 1))‖)
      Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_succ] using
      (norm_hp_tendsto D).comp (Filter.tendsto_add_atTop_nat 1)
  have hmt : Filter.Tendsto (fun N : ℕ => ‖D.spectralLinearMap (hm ((N : ℝ) + 1))‖)
      Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_succ] using
      (norm_hm_tendsto D).comp (Filter.tendsto_add_atTop_nat 1)
  have hup : Filter.Tendsto (fun N : ℕ =>
      |(a - (E N * cc 1 / cc 0) * b) /
        (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1))| *
        ‖D.spectralLinearMap (hp ((N : ℝ) + 1))‖ +
      |(b - (E N * cc 0 / cc 1) * a) /
        (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1))| *
        ‖D.spectralLinearMap (hm ((N : ℝ) + 1))‖) Filter.atTop (𝓝 0) := by
    have := ((hαt.abs).mul hpt).add ((hβt.abs).mul hmt)
    simpa using this
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hup
  have hdiff : D.spectralLinearMap (corr f a b N) - D.spectralLinearMap f =
      (-((a - (E N * cc 1 / cc 0) * b) /
        (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1)))) •
          D.spectralLinearMap (hp ((N : ℝ) + 1)) +
      (-((b - (E N * cc 0 / cc 1) * a) /
        (1 - (E N * cc 1 / cc 0) * (E N * cc 0 / cc 1)))) •
          D.spectralLinearMap (hm ((N : ℝ) + 1)) := by
    change D.spectralLinearMap (f + _ • hp ((N : ℝ) + 1) + _ • hm ((N : ℝ) + 1)) - _ = _
    rw [map_add, map_add, map_smul, map_smul]
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg]

/-- Positivity assumed only on the pole-killed class extends to every test function:
a limit of nonnegative real parts is nonnegative. -/
theorem re_nonneg_of_poleKilled (D : StripData)
    (hpos : ∀ g : testFunctions, PoleKilled (g : ℝ → ℝ) →
      0 ≤ (∑' ρ : D.Z, (D.m ρ : ℂ) * (spectralTransform g ρ * spectralTransform g (1 - ρ))).re)
    (f : testFunctions) :
    0 ≤ (∑' ρ : D.Z, (D.m ρ : ℂ) * (spectralTransform f ρ * spectralTransform f (1 - ρ))).re := by
  obtain ⟨a, ha⟩ := spectralTransform_real f 1
  obtain ⟨b, hb⟩ := spectralTransform_real f 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at ha hb
  have hq : ∀ g : testFunctions, ∑' ρ : D.Z, (D.m ρ : ℂ) *
      (spectralTransform g ρ * spectralTransform g (1 - ρ)) =
        quadraticForm D.iota (D.spectralLinearMap g) :=
    fun g => (D.quadraticForm_spectralMap g).symm
  simp only [hq] at hpos ⊢
  have hlim : Filter.Tendsto (fun N : ℕ => D.spectralLinearMap (corr f a b N)) Filter.atTop
      (𝓝 (D.spectralLinearMap f)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (norm_corr_sub_tendsto D f a b)
  have hQ := ((quadraticForm_continuous D.iota).tendsto _).comp hlim
  have hre := (Complex.continuous_re.tendsto _).comp hQ
  exact ge_of_tendsto' hre (fun N => hpos _ (corr_poleKilled f a b ha hb N))

/-- **Positivity on the pole-killed class forces the line.** The hypotheses are exactly those of
`GppGwefAssembly.online_of_pairing_nonneg`; the positivity premise is assumed only for pole-killed
test functions (`Ψf(0) = Ψf(1) = 0`) and extended to all test functions by
`re_nonneg_of_poleKilled` (translates of one fixed bump correct the two pole values, and their
weighted `ℓ²` norms tend to `0` by dominated convergence against the counting hypothesis). -/
theorem online_of_pairing_nonneg_poleKilled
    (Z : Set ℂ) (m : ℂ → ℕ)
    (hloc : ∀ R : ℝ, {ρ ∈ Z | ‖ρ‖ ≤ R}.Finite)
    (hmpos : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hcount : ∃ N : ℕ, Summable (fun ρ : Z => (m ρ : ℝ) * ((1 + ‖(ρ : ℂ)‖) ^ N)⁻¹))
    (hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hι : ∀ ρ ∈ Z, zetaInvolution ρ ∈ Z ∧ m (zetaInvolution ρ) = m ρ)
    (hconj : ∀ ρ ∈ Z, (starRingEnd ℂ) ρ ∈ Z ∧ m ((starRingEnd ℂ) ρ) = m ρ)
    (hpos : ∀ f : ℝ → ℝ, IsTestFunction f → PoleKilled f →
      0 ≤ (∑' ρ : Z, (m ρ : ℂ) * (spectralTransform f ρ * spectralTransform f (1 - ρ))).re) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  let D : StripData := ⟨Z, m, hloc, hmpos, hcount, hstrip, hι, hconj⟩
  refine GppGwefAssembly.online_of_pairing_nonneg Z m hloc hmpos hcount hstrip hι hconj ?_
  intro f hf
  exact re_nonneg_of_poleKilled D (fun g hg => hpos g g.property hg) ⟨f, hf⟩

end GppPoleKilledDensity





