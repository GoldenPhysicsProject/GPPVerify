/-
Copyright (c) 2026 Daniel Toupin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Toupin (with AI assistance from Claude Code)
-/
import GppVerify.RiemannHypothesis.ECorrEnlargedWindow
import GppVerify.RiemannHypothesis.PairingDensityAssembly
import GppVerify.RiemannHypothesis.RungOneReduction

/-!
# The sewing form on windows: specification v2 as a concrete object

The target form of the e_corr sewing problem, stated exactly and checked in the kernel.

## The form

For `N : ℕ`, the truncated spectral weight is
`w_N(r) = ρ̄(r) − Σ_{n ≤ N} 2 (Λ(n)/√n) cos(r log n)`, and for a real test function `f` the
spectral face is `Q_spec N f = (1/2π) ∫ w_N(r) ‖f̂(1/2 + ir)‖² dr`.  The lag face is
`Q_lag N f = (1/2π) ∫ ρ̄ ‖f̂‖² − Σ_{n ≤ N} (Λ(n)/√n) (a_f(log n) + a_f(−log n))` with `a_f` the
autocorrelation.

* `Qspec_eq_Qlag`: the two faces agree for every real test function (Plancherel step
  `autocorr_eq_integral_cos`), with the coefficient `Λ(n)/√n` per lag sign and `2Λ(n)/√n` per
  `±` pair.
* `Qspec_consistent`: on `WindowCoreAt L`, with `L < log (N + 1)`, enlarging the truncation
  `N ≤ N'` does not change the form, because `a_f(±log n) = 0` for `log n > L`.
* `wN_even`, `wN_continuous`, `wN_polyBdd`: `w_N` is even, continuous and of polynomial growth,
  so it is an admissible weight for `weak_even_annihilation`-type statements at fixed `N`.
* `U a f = f(· − a)` preserves test functions and the pole-kill (`poleKilled_U`), intertwines with
  multiplication by `e^{i a r}` on the critical-line transform (`hline_U`), and moves supports by
  at most `|a|` (`U_support`); it does not preserve a fixed `WindowCoreAt L`.

## The local-character layer (three separate premises)

* Level 1 `LocalUnitary α`: `|α_p| = 1` at every prime, with local coefficients
  `(log p) p^{−k/2} Re(α_p^k)` (`localCoeff`).  `real_theta_excluded`: if the `k = 1` coefficient
  equals the `F_θ` coefficient `(log p) p^{−1/2} cosh(θ log p)` for real `θ`, then `θ = 0`.
* Level 2 `GlobalCompat α τ`: `α_p = p^{iτ}` for one `τ`.  It implies level 1
  (`globalCompat_localUnitary`) and gives `Re(α_p^k) = cos(k τ log p)` (`globalCompat_coeff`).
* Level 3 `ArchTrivial τ`: `τ = 0`.  With level 2 it gives `α_p = 1` at every prime
  (`levels_two_three`), and the local coefficient is the `θ = 0` coefficient
  (`coeff_eq_zeta`).

The premises are statements about a function `α` on the primes; the module defines no
representation of `ℚ_p^×`, derives none of the three premises from the shadow package, and states
the unitarity condition at the level of local characters.
-/

open Complex MeasureTheory Set GppMeyerSpectralWeil GppArchimedeanId GppPairingDensity
  GppArithmeticReflection GppPacketPairing GppECorrEnlargedWindow GppWeilLadder
  GppRungOneReduction GppWindowCancellation

open scoped ArithmeticFunction.vonMangoldt

namespace GppSewingFormSpec

/-! ### The weight and the two faces -/

/-- The prime coefficient `Λ(n)/√n`. -/
noncomputable def pc (n : ℕ) : ℝ := (Λ n) / Real.sqrt n

/-- The truncated spectral weight `w_N`. -/
noncomputable def wN (N : ℕ) (r : ℝ) : ℝ :=
  rhoBar r - ∑ n ∈ Finset.range (N + 1), 2 * pc n * Real.cos (r * Real.log n)

/-- The spectral face. -/
noncomputable def Qspec (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, wN N r * ‖hline f r‖ ^ 2

/-- The archimedean part of the form. -/
noncomputable def Qarch (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, rhoBar r * ‖hline f r‖ ^ 2

/-- The lag face. -/
noncomputable def Qlag (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  Qarch f - ∑ n ∈ Finset.range (N + 1), pc n * (autocorr f (Real.log n) + autocorr f (-Real.log n))

theorem autocorr_neg_eq {f : ℝ → ℝ} (hf : IsTestFunction f) (v : ℝ) :
    autocorr f (-v) = autocorr f v := by
  rw [autocorr_eq_integral_cos hf, autocorr_eq_integral_cos hf]
  congr 2
  funext r
  rw [mul_neg, Real.cos_neg]

theorem integral_wN {f : ℝ → ℝ} (hf : IsTestFunction f) (N : ℕ) :
    ∫ r : ℝ, wN N r * ‖hline f r‖ ^ 2 =
      (∫ r : ℝ, rhoBar r * ‖hline f r‖ ^ 2) -
        ∑ n ∈ Finset.range (N + 1),
          2 * pc n * ∫ r : ℝ, ‖hline f r‖ ^ 2 * Real.cos (r * Real.log n) := by
  have e : ∀ r : ℝ, wN N r * ‖hline f r‖ ^ 2 =
      rhoBar r * ‖hline f r‖ ^ 2 -
        ∑ n ∈ Finset.range (N + 1),
          2 * pc n * (‖hline f r‖ ^ 2 * Real.cos (r * Real.log n)) := by
    intro r
    unfold wN
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [e]
  have h1 : Integrable (fun r : ℝ => rhoBar r * ‖hline f r‖ ^ 2) :=
    (integrable_sq_rhoBar hf).congr (Filter.Eventually.of_forall fun r => by simp only; ring)
  have h2 : ∀ n ∈ Finset.range (N + 1), Integrable
      (fun r : ℝ => 2 * pc n * (‖hline f r‖ ^ 2 * Real.cos (r * Real.log n))) :=
    fun n _ => (integrable_sq_mul_cos hf (Real.log n)).const_mul _
  rw [integral_sub h1 (integrable_finsetSum _ h2), integral_finsetSum _ h2]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul]

/-- **The two faces agree** for every real test function: the Plancherel identity
`a_f(v) = (1/2π) ∫ ‖f̂‖² cos(r v)` turns `2 Λ(n)/√n` per `±` pair into `Λ(n)/√n` per lag sign. -/
theorem Qspec_eq_Qlag {f : ℝ → ℝ} (hf : IsTestFunction f) (N : ℕ) :
    Qspec N f = Qlag N f := by
  unfold Qspec Qlag Qarch
  rw [integral_wN hf N, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [autocorr_neg_eq hf, autocorr_eq_integral_cos hf]
  ring

/-- **Consistency in the truncation.** On `WindowCoreAt L` with `L < log (N+1)`, adding further
primes leaves the form unchanged: `a_f(±log n) = 0` once `log n > L`. -/
theorem Qspec_consistent {L : ℝ} (f : WindowCoreAt L) {N N' : ℕ} (hN : L < Real.log (N + 1))
    (hNN : N ≤ N') : Qspec N' f.1 = Qspec N f.1 := by
  have hf : IsTestFunction f.1 := f.2.1
  rw [Qspec_eq_Qlag hf, Qspec_eq_Qlag hf]
  unfold Qlag
  congr 1
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
  intro n hn hn'
  have hnN : N + 1 ≤ n := by simpa [Finset.mem_range] using hn'
  have hlog : L < Real.log n := by
    refine lt_of_lt_of_le hN (Real.log_le_log (by positivity) ?_)
    exact_mod_cast hnN
  rw [autocorr_neg_eq hf, autocorr_at_lag_gt f hlog]
  simp

/-! ### The weight is even, continuous and of polynomial growth -/

theorem wN_even (N : ℕ) (r : ℝ) : wN N (-r) = wN N r := by
  unfold wN
  rw [rhoBar_neg]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [neg_mul, Real.cos_neg]

theorem wN_continuous (N : ℕ) : Continuous (wN N) := by
  unfold wN
  exact continuous_rhoBar.sub (continuous_finsetSum _ fun n _ => by fun_prop)

theorem wN_polyBdd (N : ℕ) : PolyBdd (wN N) := by
  obtain ⟨C, hC⟩ := GppECorrSewingGrowth.rhoBar_log_growth
  set S : ℝ := ∑ n ∈ Finset.range (N + 1), 2 * |pc n| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  refine ⟨|C| + S + 1, 1, fun r => ?_⟩
  have h1 : |wN N r| ≤ |rhoBar r| + S := by
    unfold wN
    refine (abs_sub _ _).trans ?_
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h2 := hC r
  have h3 : Real.log (2 + |r|) ≤ 1 + |r| := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + |r|)
    linarith
  have h4 : |C| ≥ C := le_abs_self C
  have h5 := abs_nonneg r
  rw [pow_one]
  nlinarith [abs_nonneg C]

/-! ### The dilation action -/

/-- The dilation (lag shift) `U(a) f = f(· − a)`. -/
def U (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y => f (y - a)

theorem isTestFunction_U {f : ℝ → ℝ} (hf : IsTestFunction f) (a : ℝ) :
    IsTestFunction (U a f) :=
  ⟨hf.1.comp (contDiff_id.sub contDiff_const), hf.2.comp_homeomorph (Homeomorph.subRight a)⟩

/-- Translation multiplies the transform by `e^{(s − 1/2) a}`. -/
theorem spectralTransform_U (g : ℝ → ℝ) (a : ℝ) (s : ℂ) :
    spectralTransform (U a g) s = Complex.exp ((s - 1 / 2) * (a : ℂ)) * spectralTransform g s := by
  unfold spectralTransform U
  have h : ∀ u : ℝ, ((g (u - a) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)) =
      (fun v : ℝ => Complex.exp ((s - 1 / 2) * (a : ℂ)) *
        ((g v : ℂ) * Complex.exp ((s - 1 / 2) * (v : ℂ)))) (u - a) := by
    intro u
    simp only
    rw [← mul_assoc, mul_comm (Complex.exp _) (g (u - a) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun v : ℝ => Complex.exp ((s - 1 / 2) * (a : ℂ)) *
    ((g v : ℂ) * Complex.exp ((s - 1 / 2) * (v : ℂ)))) a, integral_const_mul]

/-- **The pole-kill is preserved by `U(a)`.** -/
theorem poleKilled_U {f : ℝ → ℝ} (hk : PoleKilled f) (a : ℝ) : PoleKilled (U a f) := by
  obtain ⟨h1, h0⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [spectralTransform_U, h1, mul_zero]
  · rw [spectralTransform_U, h0, mul_zero]

/-- **Intertwining.** On the critical line `U(a)` is multiplication by `e^{i a r}`. -/
theorem hline_U (g : ℝ → ℝ) (a r : ℝ) :
    hline (U a g) r = Complex.exp (Complex.I * ((r * a : ℝ) : ℂ)) * hline g r :=
  hline_translate g a r

/-- `U(a)` moves the support by at most `|a|`. -/
theorem U_support {f : ℝ → ℝ} {L : ℝ} (hs : ∀ y : ℝ, L / 2 < |y| → f y = 0) (a : ℝ) :
    ∀ y : ℝ, L / 2 + |a| < |y| → U a f y = 0 := by
  intro y hy
  unfold U
  refine hs _ ?_
  have := abs_sub_abs_le_abs_sub y a
  linarith

/-! ### The local-character layer -/

/-- The local coefficient `(log p) p^{−k/2} Re(α^k)`. -/
noncomputable def localCoeff (α : ℂ) (p k : ℕ) : ℝ :=
  Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2) * (α ^ k).re

/-- The `F_θ` coefficient `(log p) p^{−k/2} cosh(k θ log p)`. -/
noncomputable def thetaCoeff (θ : ℝ) (p k : ℕ) : ℝ :=
  Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2) * Real.cosh (k * θ * Real.log p)

/-- **Level 1.** Unitary local characters: `|α_p| = 1` at every prime. -/
def LocalUnitary (α : ℕ → ℂ) : Prop := ∀ p : ℕ, p.Prime → ‖α p‖ = 1

/-- **Level 2.** Global compatibility: `α_p = p^{iτ}` for one `τ`. -/
def GlobalCompat (α : ℕ → ℂ) (τ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → α p = Complex.exp (Complex.I * ((τ * Real.log p : ℝ) : ℂ))

/-- **Level 3.** The archimedean character is trivial on `ℝ_{>0}`. -/
def ArchTrivial (τ : ℝ) : Prop := τ = 0

theorem coeff_prefactor_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact mul_pos (Real.log_pos h1) (Real.rpow_pos_of_pos (by linarith) _)

/-- **Level 1 excludes real `θ ≠ 0`.** A local character of modulus `1` cannot reproduce the
`F_θ` coefficient `cosh(θ log p)` at `k = 1` unless `θ = 0`: `Re α ≤ 1 ≤ cosh`, with equality
exactly at `θ = 0`. -/
theorem real_theta_excluded {α : ℕ → ℂ} (hU : LocalUnitary α) {p : ℕ} (hp : p.Prime) {θ : ℝ}
    (h : localCoeff (α p) p 1 = thetaCoeff θ p 1) : θ = 0 := by
  unfold localCoeff thetaCoeff at h
  have hpos := coeff_prefactor_pos hp 1
  have h' : (α p ^ 1).re = Real.cosh (((1 : ℕ) : ℝ) * θ * Real.log p) :=
    mul_left_cancel₀ hpos.ne' h
  rw [pow_one] at h'
  have hre : (α p).re ≤ 1 := by
    have := Complex.re_le_norm (α p)
    rwa [hU p hp] at this
  have hc : Real.cosh (((1 : ℕ) : ℝ) * θ * Real.log p) ≤ 1 := by rw [← h']; exact hre
  have hone : ¬ (1 < Real.cosh (((1 : ℕ) : ℝ) * θ * Real.log p)) := not_lt.mpr hc
  rw [Real.one_lt_cosh, not_not] at hone
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have : θ * Real.log p = 0 := by simpa using hone
  exact (mul_eq_zero.mp this).resolve_right hlog.ne'

/-- Level 2 implies level 1. -/
theorem globalCompat_localUnitary {α : ℕ → ℂ} {τ : ℝ} (h : GlobalCompat α τ) :
    LocalUnitary α := by
  intro p hp
  rw [h p hp]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Level 2 gives the cosine coefficient `Re(α_p^k) = cos(k τ log p)`. -/
theorem globalCompat_coeff {α : ℕ → ℂ} {τ : ℝ} (h : GlobalCompat α τ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : (α p ^ k).re = Real.cos (k * τ * Real.log p) := by
  rw [h p hp, ← Complex.exp_nat_mul]
  have e : (k : ℂ) * (Complex.I * ((τ * Real.log p : ℝ) : ℂ)) =
      ((k * τ * Real.log p : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]

/-- **Levels 2 and 3 together:** `α_p = 1` at every prime. -/
theorem levels_two_three {α : ℕ → ℂ} {τ : ℝ} (h2 : GlobalCompat α τ) (h3 : ArchTrivial τ)
    {p : ℕ} (hp : p.Prime) : α p = 1 := by
  rw [h2 p hp, h3]
  simp

/-- With levels 2 and 3 the local coefficient is the `θ = 0` (`ζ`) coefficient. -/
theorem coeff_eq_zeta {α : ℕ → ℂ} {τ : ℝ} (h2 : GlobalCompat α τ) (h3 : ArchTrivial τ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : localCoeff (α p) p k = thetaCoeff 0 p k := by
  unfold localCoeff thetaCoeff
  rw [levels_two_three h2 h3 hp]
  simp

/-! ### Attaching the local layer to the form's coefficients -/

/-- **The coefficient sitting in `w_N` at a prime power.** For a prime `p` and `k ≥ 1`,
`Λ(p^k)/√(p^k) = (log p) p^{−k/2}`, which is the level-3 local coefficient `localCoeff 1 p k`. -/
theorem pc_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    pc (p ^ k) = localCoeff 1 p k := by
  unfold pc localCoeff
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp,
    one_pow, Complex.one_re, mul_one]
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
    div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  congr 2
  ring

/-- The prime-power coefficient of `w_N` is the `θ = 0` (`ζ`) coefficient. -/
theorem pc_prime_pow_eq_theta_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    pc (p ^ k) = thetaCoeff 0 p k := by
  rw [pc_prime_pow hp hk]
  unfold localCoeff thetaCoeff
  simp

/-- Under levels 2 and 3 the local coefficient equals the coefficient `pc (p^k)` of `w_N`. -/
theorem coeff_eq_pc {α : ℕ → ℂ} {τ : ℝ} (h2 : GlobalCompat α τ) (h3 : ArchTrivial τ)
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) : localCoeff (α p) p k = pc (p ^ k) := by
  rw [coeff_eq_zeta h2 h3 hp k, pc_prime_pow_eq_theta_zero hp hk]

end GppSewingFormSpec

#print axioms GppSewingFormSpec.Qspec_eq_Qlag
#print axioms GppSewingFormSpec.Qspec_consistent
#print axioms GppSewingFormSpec.wN_polyBdd
#print axioms GppSewingFormSpec.real_theta_excluded
#print axioms GppSewingFormSpec.coeff_eq_pc
