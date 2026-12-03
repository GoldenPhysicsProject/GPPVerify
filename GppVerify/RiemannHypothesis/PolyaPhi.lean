import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pólya's `Φ`: the theta kernel on the log-scale axis, and its double-exponential decay

Write `θ(x) = Σ_{n∈ℤ} e^{-πn²x}` and set, on the log-scale axis `u = log ω`,

`T(u) = e^{u/2} · θ(e^{2u})`,    `Φ(u) = ½ (T''(u) − T(u)/4)`.

* `T_neg`: **`T` is even** — the theta functional equation `θ(1/x) = √x · θ(x)` in the variable `u`.
* `T_contDiff`: `T` is infinitely differentiable (`jacobiTheta` is holomorphic on the upper half-plane).
* `Phi_neg`: **`Φ` is even**, since `T` is.
* `abs_Phi_le`: for `u ≥ 1`, `|Φ(u)| ≤ 132 · exp(−e^{2u})`, by Cauchy estimates for the holomorphic
  function `gc(z) = e^{z/2}(θ(i e^{2z}) − 1)` on discs of radius `1/4`, together with Mathlib's
  bound `‖θ(τ) − 1‖ ≤ 4 e^{−π Im τ}`. (`(D² − ¼)` annihilates the pole part `e^{u/2}` of `T`.)
* `Phi_decay`: **`|Φ(u)| ≤ C · exp(−e^{2|u|})` for all `u`**, using `Phi_neg` for `u ≤ −1` and
  continuity on `[−1, 1]`.

Numerically (30 digits), `Φ` agrees with Pólya's explicit series
`2 Σ (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}`, and its Fourier transform is `ξ(½ + it)`;
that identity is the content of the next module.

Status: all statements **proved**. Imports Mathlib only. No `sorry`, no axiom.
-/

open Complex Filter Topology Metric HurwitzZeta
open scoped ContDiff Real

namespace GppPolyaPhi

/-- The theta kernel on the log-scale axis: `T(u) = e^{u/2} · θ(e^{2u})`, `θ(x) = Σ_{n∈ℤ} e^{-π n² x}`. -/
noncomputable def T (u : ℝ) : ℝ := Real.exp (u / 2) * evenKernel 0 (Real.exp (2 * u))

/-- **`T` is even**: the theta functional equation `θ(1/x) = √x θ(x)` in the log variable. -/
theorem T_neg (u : ℝ) : T (-u) = T u := by
  unfold T
  have h := evenKernel_functional_equation 0 (Real.exp (-(2 * u)))
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  have e1 : (1 : ℝ) / Real.exp (-(2 * u)) = Real.exp (2 * u) := by
    rw [one_div, ← Real.exp_neg, neg_neg]
  have e2 : Real.exp (-(2 * u)) ^ (1 / 2 : ℝ) = Real.exp (-u) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [e1, e2] at h
  rw [show 2 * -u = -(2 * u) by ring, h, show -u / 2 = -(u / 2) by ring]
  have h0 : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
  have h3 : Real.exp (-(u / 2)) * (1 / Real.exp (-u)) = Real.exp (u / 2) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, h3]



/-- `θ(x) = jacobiTheta(i x)` for `x > 0`. -/
theorem evenKernel_zero_eq (x : ℝ) : ((evenKernel 0 x : ℝ) : ℂ) = jacobiTheta (I * x) := by
  have := evenKernel_def 0 x
  simpa [jacobiTheta_eq_jacobiTheta₂] using this

theorem contDiff_jacobiTheta_comp :
    ContDiff ℝ ∞ (fun u : ℝ => jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ))) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hpos : 0 < (I * ((Real.exp (2 * u) : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using Real.exp_pos (2 * u)
  have hA : AnalyticAt ℂ jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ)) := by
    have hd : DifferentiableOn ℂ jacobiTheta {τ : ℂ | 0 < τ.im} := fun τ hτ =>
      (differentiableAt_jacobiTheta hτ).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im) _ hpos
  have hC' : ContDiffAt ℝ ∞ jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ)) :=
    (hA.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hin : ContDiffAt ℝ ∞ (fun u : ℝ => I * ((Real.exp (2 * u) : ℝ) : ℂ)) u := by
    have : ContDiff ℝ ∞ (fun u : ℝ => I * ((Real.exp (2 * u) : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    exact this.contDiffAt
  exact hC'.comp u hin

theorem T_contDiff : ContDiff ℝ ∞ T := by
  have h : ContDiff ℝ ∞ (fun u : ℝ => (jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ))).re) :=
    Complex.reCLM.contDiff.comp contDiff_jacobiTheta_comp
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (u / 2) *
      (jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ))).re) :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul h
  have e : T = fun u : ℝ => Real.exp (u / 2) *
      (jacobiTheta (I * ((Real.exp (2 * u) : ℝ) : ℂ))).re := by
    funext u
    unfold T
    rw [← evenKernel_zero_eq]
    simp
  rw [e]; exact h2


/-- The complex-analytic remainder `e^{z/2}(θ(i e^{2z}) − 1)`. -/
noncomputable def gc (z : ℂ) : ℂ := cexp (z / 2) * (jacobiTheta (I * cexp (2 * z)) - 1)

/-- The region where the theta series converges: `Re e^{2z} > 0`. -/
def U : Set ℂ := {z | 0 < (cexp (2 * z)).re}

theorem isOpen_U : IsOpen U :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))

theorem im_I_mul_exp (z : ℂ) : (I * cexp (2 * z)).im = (cexp (2 * z)).re := by
  simp [Complex.mul_im]

theorem gc_differentiableOn : DifferentiableOn ℂ gc U := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun z => I * cexp (2 * z)) z := by fun_prop
  have hz' : 0 < (I * cexp (2 * z)).im := by rw [im_I_mul_exp]; exact hz
  have h2 := (differentiableAt_jacobiTheta hz').comp z h1
  exact ((differentiableAt_id.div_const 2).cexp.mul (h2.sub_const 1)).differentiableWithinAt

/-- Size of `gc` where `Re e^{2z} ≥ 2`. -/
theorem norm_gc_le {z : ℂ} (hz : 2 ≤ (cexp (2 * z)).re) :
    ‖gc z‖ ≤ Real.exp (z.re / 2) * (4 * Real.exp (-π * (cexp (2 * z)).re)) := by
  have hpos : 0 < (I * cexp (2 * z)).im := by rw [im_I_mul_exp]; linarith
  have h := norm_jacobiTheta_sub_one_le hpos
  rw [im_I_mul_exp] at h
  have hexp : ‖cexp (z / 2)‖ = Real.exp (z.re / 2) := by
    rw [Complex.norm_exp]; simp
  have hs : Real.exp (-π * (cexp (2 * z)).re) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (π * (cexp (2 * z)).re) := by
      have := Real.add_one_le_exp (π * (cexp (2 * z)).re)
      nlinarith [Real.pi_gt_three]
    have : Real.exp (-π * (cexp (2 * z)).re) = (Real.exp (π * (cexp (2 * z)).re))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this]
    calc (Real.exp (π * (cexp (2 * z)).re))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have hden : 1 / 2 ≤ 1 - Real.exp (-π * (cexp (2 * z)).re) := by linarith
  have hq : 2 / (1 - Real.exp (-π * (cexp (2 * z)).re)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hE : 0 ≤ Real.exp (-π * (cexp (2 * z)).re) := (Real.exp_pos _).le
  unfold gc
  rw [norm_mul, hexp]
  gcongr
  calc ‖jacobiTheta (I * cexp (2 * z)) - 1‖
      ≤ 2 / (1 - Real.exp (-π * (cexp (2 * z)).re)) * Real.exp (-π * (cexp (2 * z)).re) := h
    _ ≤ 4 * Real.exp (-π * (cexp (2 * z)).re) := by gcongr


/-- On the disc of radius `1/4` around a real `u ≥ 1`, `Re e^{2z} ≥ (7/16) e^{2u}`. -/
theorem re_exp_two_mul_ge {u : ℝ} {z : ℂ} (hz : z ∈ closedBall (u : ℂ) (1 / 4)) :
    7 / 16 * Real.exp (2 * u) ≤ (cexp (2 * z)).re := by
  have hd : ‖z - (u : ℂ)‖ ≤ 1 / 4 := by simpa [Complex.dist_eq] using hz
  have hre : |z.re - u| ≤ 1 / 4 := by
    have := Complex.abs_re_le_norm (z - (u : ℂ)); simp at this; linarith
  have him : |z.im| ≤ 1 / 4 := by
    have := Complex.abs_im_le_norm (z - (u : ℂ)); simp at this; linarith
  rw [Complex.exp_re]
  have hcos : 7 / 8 ≤ Real.cos ((2 * z).im) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (2 * z).im)
    have h2 : ((2 * z).im) ^ 2 ≤ 1 / 4 := by
      have : (2 * z).im = 2 * z.im := by simp
      rw [this]
      have := abs_le.mp him
      nlinarith
    linarith
  have hexp : Real.exp (2 * u) / 2 ≤ Real.exp ((2 * z).re) := by
    have h1 : 2 * u - 1 / 2 ≤ (2 * z).re := by
      have : (2 * z).re = 2 * z.re := by simp
      rw [this]; have := abs_le.mp hre; linarith
    have h2 : Real.exp (2 * u - 1 / 2) ≤ Real.exp ((2 * z).re) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (2 * u) / 2 ≤ Real.exp (2 * u - 1 / 2) := by
      rw [Real.exp_sub]
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have h4 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith
      have h5 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
      have hp := Real.exp_pos (2 * u)
      have hq := Real.exp_pos (1 / 2 : ℝ)
      have hinv : (Real.exp (1 / 2))⁻¹ ≥ 1 / 2 := by rw [← h5]; exact h4
      have hmul : Real.exp (1 / 2) * (Real.exp (1 / 2))⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
      have hle : Real.exp (1 / 2) ≤ 2 := by nlinarith
      exact div_le_div_of_nonneg_left hp.le hq hle
    linarith
  have hE := Real.exp_pos (2 * u)
  nlinarith [Real.exp_pos ((2 * z).re)]

theorem two_le_of_ge {u : ℝ} (hu : 1 ≤ u) : (2 : ℝ) ≤ 7 / 16 * Real.exp (2 * u) := by
  have h1 : Real.exp 2 ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_gt_d9
  nlinarith

/-- The common bound for `gc` on the disc of radius `1/4` around a real `u ≥ 1`. -/
noncomputable def Bf (u : ℝ) : ℝ :=
  Real.exp ((u + 1 / 4) / 2) * (4 * Real.exp (-π * (7 / 16 * Real.exp (2 * u))))

theorem norm_gc_le_Bf {u : ℝ} (hu : 1 ≤ u) {z : ℂ} (hz : z ∈ closedBall (u : ℂ) (1 / 4)) :
    ‖gc z‖ ≤ Bf u := by
  have hge := re_exp_two_mul_ge hz
  have h2 := two_le_of_ge hu
  have hre : z.re ≤ u + 1 / 4 := by
    have hd : ‖z - (u : ℂ)‖ ≤ 1 / 4 := by simpa [Complex.dist_eq] using hz
    have := Complex.abs_re_le_norm (z - (u : ℂ)); simp at this
    have := (abs_le.mp this).2; linarith
  have e1 : Real.exp (z.re / 2) ≤ Real.exp ((u + 1 / 4) / 2) := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-π * (cexp (2 * z)).re) ≤ Real.exp (-π * (7 / 16 * Real.exp (2 * u))) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  refine (norm_gc_le (by linarith)).trans ?_
  unfold Bf
  exact mul_le_mul e1 (by linarith) (by positivity) (by positivity)

theorem closedBall_subset_U {u : ℝ} : closedBall (u : ℂ) (1 / 4) ⊆ U := by
  intro z hz
  have := re_exp_two_mul_ge hz
  have := Real.exp_pos (2 * u)
  show 0 < (cexp (2 * z)).re
  linarith


theorem deriv_gc_le {u : ℝ} (hu : 1 ≤ u) {z : ℂ} (hz : z ∈ closedBall (u : ℂ) (1 / 8)) :
    ‖deriv gc z‖ ≤ 8 * Bf u := by
  have hsub : closedBall z (1 / 8) ⊆ closedBall (u : ℂ) (1 / 4) := by
    intro w hw
    rw [mem_closedBall] at hw hz ⊢
    have := dist_triangle w z (u : ℂ); linarith
  have hd : DiffContOnCl ℂ gc (ball z (1 / 8)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by norm_num)]
    exact gc_differentiableOn.mono ((hsub.trans (closedBall_subset_U)))
  have hC : ∀ w ∈ sphere z (1 / 8), ‖gc w‖ ≤ Bf u := fun w hw =>
    norm_gc_le_Bf hu (hsub (sphere_subset_closedBall hw))
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hd hC
  calc ‖deriv gc z‖ ≤ Bf u / (1 / 8) := this
    _ = 8 * Bf u := by ring

theorem deriv_deriv_gc_le {u : ℝ} (hu : 1 ≤ u) : ‖deriv (deriv gc) (u : ℂ)‖ ≤ 64 * Bf u := by
  have hU : closedBall (u : ℂ) (1 / 8) ⊆ U :=
    (closedBall_subset_closedBall (by norm_num)).trans (closedBall_subset_U)
  have hdd : DifferentiableOn ℂ (deriv gc) U := gc_differentiableOn.deriv isOpen_U
  have hd : DiffContOnCl ℂ (deriv gc) (ball (u : ℂ) (1 / 8)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by norm_num)]
    exact hdd.mono hU
  have hC : ∀ w ∈ sphere (u : ℂ) (1 / 8), ‖deriv gc w‖ ≤ 8 * Bf u := fun w hw =>
    deriv_gc_le hu (sphere_subset_closedBall hw)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hd hC
  calc ‖deriv (deriv gc) (u : ℂ)‖ ≤ 8 * Bf u / (1 / 8) := this
    _ = 64 * Bf u := by ring



/-! ### Transfer to the real line -/

/-- `G(u) = T(u) − e^{u/2}`: the part of `T` that decays. -/
noncomputable def G (u : ℝ) : ℝ := T u - Real.exp (u / 2)

theorem ofReal_G (u : ℝ) : ((G u : ℝ) : ℂ) = gc (u : ℂ) := by
  have h := evenKernel_zero_eq (Real.exp (2 * u))
  have hT : ((T u : ℝ) : ℂ) = cexp ((u : ℂ) / 2) * jacobiTheta (I * cexp (2 * (u : ℂ))) := by
    unfold T
    push_cast
    rw [h]
    push_cast; rfl
  have hE : ((Real.exp (u / 2) : ℝ) : ℂ) = cexp ((u : ℂ) / 2) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  unfold G gc
  rw [Complex.ofReal_sub, hT, hE]
  ring

theorem real_in_U (y : ℝ) : (y : ℂ) ∈ U := by
  show 0 < (cexp (2 * (y : ℂ))).re
  have : (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

theorem G_contDiff : ContDiff ℝ ∞ G :=
  T_contDiff.sub (Real.contDiff_exp.comp (contDiff_id.div_const 2))

/-- Transfer of derivatives between a real function and its complex extension. -/
theorem deriv_transfer {F : ℝ → ℝ} {H : ℂ → ℂ} (hF : Differentiable ℝ F)
    (hH : ∀ y : ℝ, DifferentiableAt ℂ H (y : ℂ)) (hFH : ∀ y : ℝ, ((F y : ℝ) : ℂ) = H (y : ℂ))
    (y : ℝ) : ((deriv F y : ℝ) : ℂ) = deriv H (y : ℂ) := by
  have h1 : HasDerivAt (fun x : ℝ => ((F x : ℝ) : ℂ)) ((deriv F y : ℝ) : ℂ) y :=
    (hF y).hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => H (x : ℂ)) (deriv H (y : ℂ)) y :=
    (hH y).hasDerivAt.comp_ofReal
  have h3 : (fun x : ℝ => ((F x : ℝ) : ℂ)) = fun x : ℝ => H (x : ℂ) := funext hFH
  rw [h3] at h1
  exact h1.unique h2

theorem deriv_G_transfer (y : ℝ) : ((deriv G y : ℝ) : ℂ) = deriv gc (y : ℂ) :=
  deriv_transfer (G_contDiff.differentiable (by simp))
    (fun y => (gc_differentiableOn.differentiableAt (isOpen_U.mem_nhds (real_in_U y)))) ofReal_G y

theorem deriv_deriv_G_transfer (y : ℝ) :
    ((deriv (deriv G) y : ℝ) : ℂ) = deriv (deriv gc) (y : ℂ) := by
  refine deriv_transfer ?_ ?_ ?_ y
  · exact ((contDiff_infty_iff_deriv.mp G_contDiff).2).differentiable (by simp)
  · intro y
    exact (gc_differentiableOn.deriv isOpen_U).differentiableAt (isOpen_U.mem_nhds (real_in_U y))
  · exact deriv_G_transfer

/-- **Pólya's `Φ`**, on the log-scale axis: `Φ = ½ (T'' − T/4)`. -/
noncomputable def Phi (u : ℝ) : ℝ := (deriv (deriv T) u - T u / 4) / 2

theorem Phi_eq_G (u : ℝ) : Phi u = (deriv (deriv G) u - G u / 4) / 2 := by
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (x / 2) / 2) x := by
    intro x
    have := ((hasDerivAt_id x).div_const 2).exp
    simpa [mul_comm, div_eq_mul_inv] using this
  have hE2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x / 2) / 2) (Real.exp (x / 2) / 4) x := by
    intro x; have := (hE x).div_const 2; rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at this
  have hT1 : deriv T = fun x => deriv G x + Real.exp (x / 2) / 2 := by
    funext x
    have hG : HasDerivAt G (deriv G x) x := (G_contDiff.differentiable (by simp) x).hasDerivAt
    have : T = fun x => G x + Real.exp (x / 2) := by funext x; unfold G; ring
    rw [this]; exact (hG.add (hE x)).deriv
  have hT2 : deriv (deriv T) u = deriv (deriv G) u + Real.exp (u / 2) / 4 := by
    rw [hT1]
    have hG' : HasDerivAt (deriv G) (deriv (deriv G) u) u :=
      (((contDiff_infty_iff_deriv.mp G_contDiff).2).differentiable (by simp) u).hasDerivAt
    exact (hG'.add (hE2 u)).deriv
  unfold Phi G
  rw [hT2]; unfold G; ring


theorem Bf_le {u : ℝ} (hu : 1 ≤ u) : Bf u ≤ 4 * Real.exp (-Real.exp (2 * u)) := by
  unfold Bf
  have hE : 2 * u + 1 ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h : (u + 1 / 4) / 2 + -π * (7 / 16 * Real.exp (2 * u)) ≤ -Real.exp (2 * u) := by
    nlinarith [Real.pi_gt_three, Real.exp_pos (2 * u)]
  calc Real.exp ((u + 1 / 4) / 2) * (4 * Real.exp (-π * (7 / 16 * Real.exp (2 * u))))
      = 4 * Real.exp ((u + 1 / 4) / 2 + -π * (7 / 16 * Real.exp (2 * u))) := by
        rw [Real.exp_add]; ring
    _ ≤ 4 * Real.exp (-Real.exp (2 * u)) := by gcongr

/-- For `u ≥ 1`: `|Φ(u)| ≤ 132 · exp(−e^{2u})`. -/
theorem abs_Phi_le {u : ℝ} (hu : 1 ≤ u) : |Phi u| ≤ 132 * Real.exp (-Real.exp (2 * u)) := by
  have h1 : |deriv (deriv G) u| ≤ 64 * Bf u := by
    have := deriv_deriv_gc_le hu
    rw [← deriv_deriv_G_transfer u, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have h2 : |G u| ≤ Bf u := by
    have := norm_gc_le_Bf hu (z := (u : ℂ)) (by simp)
    rw [← ofReal_G u, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have h3 := Bf_le hu
  have hB : 0 ≤ Bf u := (abs_nonneg _).trans h2
  rw [Phi_eq_G, abs_div, abs_two]
  have : |deriv (deriv G) u - G u / 4| ≤ 64 * Bf u + Bf u := by
    calc |deriv (deriv G) u - G u / 4| ≤ |deriv (deriv G) u| + |G u / 4| := abs_sub _ _
      _ ≤ 64 * Bf u + Bf u := by
        have : |G u / 4| ≤ Bf u := by
          rw [abs_div]; norm_num; linarith
        linarith
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

theorem deriv_deriv_T_neg (u : ℝ) : deriv (deriv T) (-u) = deriv (deriv T) u := by
  have h1 : ∀ x : ℝ, deriv T x = -deriv T (-x) := by
    intro x
    have : (fun x => T (-x)) = T := funext T_neg
    have h := deriv_comp_neg (f := T) (x := x)
    rw [this] at h
    exact h
  have h2 : deriv T = fun x => -deriv T (-x) := funext h1
  have := deriv_comp_neg (f := deriv T) (x := u)
  have h3 : deriv (deriv T) u = deriv (fun x => -deriv T (-x)) u := by rw [← h2]
  calc deriv (deriv T) (-u) = -(-deriv (deriv T) (-u)) := by ring
    _ = -deriv (fun x => deriv T (-x)) u := by rw [this]
    _ = deriv (fun x => -deriv T (-x)) u := (deriv.neg).symm
    _ = deriv (deriv T) u := h3.symm

theorem Phi_neg (u : ℝ) : Phi (-u) = Phi u := by
  unfold Phi; rw [deriv_deriv_T_neg, T_neg]

theorem continuous_Phi : Continuous Phi := by
  have h1 := (contDiff_infty_iff_deriv.mp T_contDiff).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  exact ((h2.continuous).sub (T_contDiff.continuous.div_const 4)).div_const 2

/-- **Decay of Pólya's `Φ`**: double-exponential in `e^{2|u|}`. -/
theorem Phi_decay : ∃ C : ℝ, ∀ u : ℝ, |Phi u| ≤ C * Real.exp (-Real.exp (2 * |u|)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_Phi.continuousOn
  refine ⟨max 132 (M * Real.exp (Real.exp 2)), fun u => ?_⟩
  by_cases hu : 1 ≤ |u|
  · have hP : |Phi u| ≤ 132 * Real.exp (-Real.exp (2 * |u|)) := by
      rcases abs_choice u with h | h
      · rw [h] at hu ⊢; exact abs_Phi_le hu
      · rw [h] at hu ⊢; rw [← Phi_neg]; simpa using abs_Phi_le hu
    exact hP.trans (by gcongr; exact le_max_left _ _)
  · rw [not_le] at hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_lt.mp hu], by linarith [abs_lt.mp hu]⟩
    have h1 := hM u hu'
    rw [Real.norm_eq_abs] at h1
    have h2 : Real.exp (-Real.exp 2) ≤ Real.exp (-Real.exp (2 * |u|)) := by
      apply Real.exp_le_exp.mpr
      have : Real.exp (2 * |u|) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3 : M * Real.exp (Real.exp 2) * Real.exp (-Real.exp 2) = M := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hM0 : 0 ≤ M * Real.exp (Real.exp 2) :=
      mul_nonneg ((abs_nonneg _).trans h1) (Real.exp_pos _).le
    calc |Phi u| ≤ M := h1
      _ = M * Real.exp (Real.exp 2) * Real.exp (-Real.exp 2) := h3.symm
      _ ≤ M * Real.exp (Real.exp 2) * Real.exp (-Real.exp (2 * |u|)) :=
          mul_le_mul_of_nonneg_left h2 hM0
      _ ≤ max 132 (M * Real.exp (Real.exp 2)) * Real.exp (-Real.exp (2 * |u|)) := by
          gcongr; exact le_max_right _ _

end GppPolyaPhi

#print axioms GppPolyaPhi.T_neg
#print axioms GppPolyaPhi.T_contDiff
#print axioms GppPolyaPhi.Phi_neg
#print axioms GppPolyaPhi.abs_Phi_le
#print axioms GppPolyaPhi.Phi_decay
